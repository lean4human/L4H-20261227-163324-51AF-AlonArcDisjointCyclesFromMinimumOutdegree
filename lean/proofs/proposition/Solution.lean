import Target

private def PacksVDisj {V : Type} (A : V → V → Prop) (r : ℕ) : Prop :=
  ∃ (m : Fin r → ℕ) (c : ∀ i, Fin (m i) → V),
    (∀ i, 0 < m i ∧ Function.Injective (c i) ∧
      ∀ j, A (c i j) (c i (finRotate (m i) j))) ∧
    ∀ i j, i ≠ j → Disjoint (Set.range (c i)) (Set.range (c j))

private lemma vdisj_to_arcdisj {V : Type} {A : V → V → Prop} {r : ℕ}
    (h : PacksVDisj A r) : PacksDirectedCycles A r := by
  rcases h with ⟨m, c, hcyc, hdisj⟩
  refine ⟨m, c, hcyc, fun i j hij => ?_⟩
  rw [Set.disjoint_left]
  intro p hp1 hp2
  rcases hp1 with ⟨a, rfl⟩
  rcases hp2 with ⟨b, hb⟩
  have h1 : c j b = c i a := congrArg Prod.fst hb
  exact Set.disjoint_left.mp (hdisj i j hij) ⟨a, rfl⟩ ⟨b, h1⟩

private lemma finRotate_val_eq {n : ℕ} (hn : 0 < n) (j : Fin n) :
    (finRotate n j).val = if j.val + 1 < n then j.val + 1 else 0 := by
  cases n with
  | zero => omega
  | succ k =>
    rw [coe_finRotate]
    have hj : j.val < k + 1 := j.isLt
    split_ifs with h1 h2 h3
    · exfalso
      have := congrArg Fin.val h1
      simp only [Fin.val_last] at this
      omega
    · rfl
    · rfl
    · exfalso
      apply h1
      apply Fin.ext
      simp only [Fin.val_last]
      omega

private lemma has_one_cycle {V : Type} [Fintype V] [Nonempty V]
    (A : V → V → Prop) [DecidableRel A]
    (hd : ∀ v, 1 ≤ (Finset.univ.filter (A v)).card) :
    PacksVDisj A 1 := by
  have hex : ∀ v : V, ∃ w : V, A v w := fun v => by
    have hne : (Finset.univ.filter (A v)).Nonempty :=
      Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hd v))
    rcases hne with ⟨w, hw⟩
    exact ⟨w, (Finset.mem_filter.mp hw).2⟩
  choose f hf using hex
  let v0 : V := Classical.arbitrary V
  let seq : ℕ → V := fun t => f^[t] v0
  have hnotinj : ¬ Function.Injective seq := by
    intro hinj
    have hcard : Fintype.card (Fin (Fintype.card V + 1)) ≤ Fintype.card V :=
      Fintype.card_le_of_injective (fun t : Fin (Fintype.card V + 1) => seq t.val)
        (fun a b hab => Fin.ext (hinj hab))
    rw [Fintype.card_fin] at hcard
    omega
  have hrep : ∃ d : ℕ, 0 < d ∧ ∃ a : ℕ, seq (a + d) = seq a := by
    unfold Function.Injective at hnotinj
    push Not at hnotinj
    rcases hnotinj with ⟨x, y, hxy, hne⟩
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨y - x, by omega, x, by rw [Nat.add_sub_cancel' (Nat.le_of_lt hlt)]; exact hxy.symm⟩
    · exact ⟨x - y, by omega, y, by rw [Nat.add_sub_cancel' (Nat.le_of_lt hgt)]; exact hxy⟩
  classical
  let d := Nat.find hrep
  have hd_spec : 0 < d ∧ ∃ a : ℕ, seq (a + d) = seq a := Nat.find_spec hrep
  rcases hd_spec with ⟨hd_pos, a, ha⟩
  refine ⟨fun _ => d, fun _ j => seq (a + j.val), ?_,
    fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  intro i
  refine ⟨hd_pos, ?_, ?_⟩
  · intro x y hxy
    have hx : x.val < d := x.isLt
    have hy : y.val < d := y.isLt
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hlt_d : y.val - x.val < d := by omega
      have hpos : 0 < y.val - x.val := by omega
      have heq : seq ((a + x.val) + (y.val - x.val)) = seq (a + x.val) := by
        have hadd : (a + x.val) + (y.val - x.val) = a + y.val := by omega
        rw [hadd]
        exact hxy.symm
      exact Nat.find_min hrep hlt_d ⟨hpos, a + x.val, heq⟩
    · have hlt_d : x.val - y.val < d := by omega
      have hpos : 0 < x.val - y.val := by omega
      have heq : seq ((a + y.val) + (x.val - y.val)) = seq (a + y.val) := by
        have hadd : (a + y.val) + (x.val - y.val) = a + x.val := by omega
        rw [hadd]
        exact hxy
      exact Nat.find_min hrep hlt_d ⟨hpos, a + y.val, heq⟩
  · intro j
    dsimp only
    have hrot := finRotate_val_eq hd_pos j
    have hjlt : j.val < d := j.isLt
    by_cases hlt : j.val + 1 < d
    · have hrot' : (finRotate d j).val = j.val + 1 := by
        rw [hrot]; split_ifs <;> omega
      rw [hrot']
      have hadd : a + (j.val + 1) = (a + j.val) + 1 := by omega
      rw [hadd]
      change A (f^[a + j.val] v0) (f^[(a + j.val) + 1] v0)
      rw [Function.iterate_succ_apply']
      exact hf _
    · have hrot' : (finRotate d j).val = 0 := by
        rw [hrot]; split_ifs <;> omega
      rw [hrot', Nat.add_zero]
      have hj : a + j.val + 1 = a + d := by omega
      have hstep : A (seq (a + j.val)) (seq (a + j.val + 1)) := by
        change A (f^[a + j.val] v0) (f^[(a + j.val) + 1] v0)
        rw [Function.iterate_succ_apply']
        exact hf _
      rw [hj, ha] at hstep
      exact hstep

private lemma packsVDisj_equiv {V W : Type} (e : V ≃ W)
    {A : V → V → Prop} {B : W → W → Prop} {r : ℕ}
    (hAB : ∀ u v, A u v → B (e u) (e v))
    (h : PacksVDisj A r) : PacksVDisj B r := by
  rcases h with ⟨m, c, hcyc, hdisj⟩
  refine ⟨m, fun i j => e (c i j), fun i => ?_, fun i j hij => ?_⟩
  · rcases hcyc i with ⟨hm, hinj, hadj⟩
    exact ⟨hm, e.injective.comp hinj, fun j => hAB _ _ (hadj j)⟩
  · rw [Set.disjoint_left]
    intro w hw1 hw2
    rcases hw1 with ⟨a, rfl⟩
    rcases hw2 with ⟨b, hb⟩
    exact Set.disjoint_left.mp (hdisj i j hij) ⟨a, rfl⟩ ⟨b, e.injective hb⟩

private lemma has_source_of_no_cycle {V : Type} [Fintype V] [Nonempty V]
    (A : V → V → Prop) [DecidableRel A]
    (hno : ¬ PacksVDisj A 1) :
    ∃ u : V, ∀ w : V, ¬ A w u := by
  by_contra h
  push Not at h
  have hrev : PacksVDisj (fun u w => A w u) 1 := by
    apply has_one_cycle (fun u w => A w u)
    intro v
    rcases h v with ⟨w, hw⟩
    exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
  rcases hrev with ⟨m, c, hcyc, _⟩
  rcases hcyc 0 with ⟨hm, hinj, hadj⟩
  let rev : Fin (m 0) ≃ Fin (m 0) :=
    { toFun := fun j => ⟨m 0 - 1 - j.val, by omega⟩
      invFun := fun j => ⟨m 0 - 1 - j.val, by omega⟩
      left_inv := fun j => by apply Fin.ext; dsimp; omega
      right_inv := fun j => by apply Fin.ext; dsimp; omega }
  apply hno
  refine ⟨fun _ => m 0, fun _ j => c 0 (rev j), ?_,
    fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  intro i
  refine ⟨hm, hinj.comp rev.injective, fun j => ?_⟩
  dsimp only
  have hrot1 := finRotate_val_eq hm j
  have hrot2 := finRotate_val_eq hm (rev (finRotate (m 0) j))
  have hstep : finRotate (m 0) (rev (finRotate (m 0) j)) = rev j := by
    apply Fin.ext
    rw [hrot2]
    change (if (m 0 - 1 - (finRotate (m 0) j).val) + 1 < m 0
      then (m 0 - 1 - (finRotate (m 0) j).val) + 1 else 0) = m 0 - 1 - j.val
    rw [hrot1]
    have hj : j.val < m 0 := j.isLt
    split_ifs <;> omega
  have hA := hadj (rev (finRotate (m 0) j))
  rw [hstep] at hA
  exact hA

private lemma packsDirectedCycles_append {V : Type} {A : V → V → Prop} {r1 r2 : ℕ}
    {A1 A2 : V → V → Prop}
    (h1 : PacksDirectedCycles A1 r1) (h2 : PacksDirectedCycles A2 r2)
    (hsub1 : ∀ u v, A1 u v → A u v) (hsub2 : ∀ u v, A2 u v → A u v)
    (hdisj : ∀ u v, ¬ (A1 u v ∧ A2 u v)) :
    PacksDirectedCycles A (r1 + r2) := by
  rcases h1 with ⟨m1, c1, hc1, hd1⟩
  rcases h2 with ⟨m2, c2, hc2, hd2⟩
  let m : Fin (r1 + r2) → ℕ := fun i =>
    if h : i.val < r1 then m1 ⟨i.val, h⟩ else m2 ⟨i.val - r1, by omega⟩
  let c : ∀ i : Fin (r1 + r2), Fin (m i) → V := fun i =>
    if h : i.val < r1 then
      fun j => c1 ⟨i.val, h⟩ (j.cast (by simp [m, h]))
    else
      fun j => c2 ⟨i.val - r1, by omega⟩ (j.cast (by simp [m, h]))
  refine ⟨m, c, ?_, ?_⟩
  · intro i
    by_cases h : i.val < r1
    · have hm : m i = m1 ⟨i.val, h⟩ := by simp [m, h]
      rcases hc1 ⟨i.val, h⟩ with ⟨hm1, hinj1, hadj1⟩
      refine ⟨by rw [hm]; exact hm1, ?_, ?_⟩
      · intro a b hab
        simp only [c, h, ↓reduceDIte] at hab
        have hcast := hinj1 hab
        exact Fin.ext (by simpa using congrArg Fin.val hcast)
      · intro j
        simp only [c, h, ↓reduceDIte]
        have hrot : (finRotate (m i) j).cast hm = finRotate (m1 ⟨i.val, h⟩) (j.cast hm) := by
          apply Fin.ext
          simp only [Fin.val_cast]
          rw [finRotate_val_eq (by rw [hm]; exact hm1), finRotate_val_eq hm1]
          simp [hm]
        rw [hrot]
        exact hsub1 _ _ (hadj1 _)
    · have hm : m i = m2 ⟨i.val - r1, by omega⟩ := by simp [m, h]
      rcases hc2 ⟨i.val - r1, by omega⟩ with ⟨hm2, hinj2, hadj2⟩
      refine ⟨by rw [hm]; exact hm2, ?_, ?_⟩
      · intro a b hab
        simp only [c, h, ↓reduceDIte] at hab
        have hcast := hinj2 hab
        exact Fin.ext (by simpa using congrArg Fin.val hcast)
      · intro j
        simp only [c, h, ↓reduceDIte]
        have hrot : (finRotate (m i) j).cast hm =
            finRotate (m2 ⟨i.val - r1, by omega⟩) (j.cast hm) := by
          apply Fin.ext
          simp only [Fin.val_cast]
          rw [finRotate_val_eq (by rw [hm]; exact hm2), finRotate_val_eq hm2]
          simp [hm]
        rw [hrot]
        exact hsub2 _ _ (hadj2 _)
  · intro i j hij
    rw [Set.disjoint_left]
    intro p hp1 hp2
    rcases hp1 with ⟨a, rfl⟩
    rcases hp2 with ⟨b, hb⟩
    by_cases hi : i.val < r1 <;> by_cases hj : j.val < r1
    · have hne : (⟨i.val, hi⟩ : Fin r1) ≠ ⟨j.val, hj⟩ := by
        intro heq
        exact hij (Fin.ext (by simpa using congrArg Fin.val heq))
      have hm_i : m i = m1 ⟨i.val, hi⟩ := by simp [m, hi]
      have hm_j : m j = m1 ⟨j.val, hj⟩ := by simp [m, hj]
      have hrot_i : (finRotate (m i) a).cast hm_i = finRotate (m1 ⟨i.val, hi⟩) (a.cast hm_i) := by
        apply Fin.ext; simp only [Fin.val_cast]
        rw [finRotate_val_eq (by rw [hm_i]; exact (hc1 _).1), finRotate_val_eq (hc1 _).1]; simp [hm_i]
      have hrot_j : (finRotate (m j) b).cast hm_j = finRotate (m1 ⟨j.val, hj⟩) (b.cast hm_j) := by
        apply Fin.ext; simp only [Fin.val_cast]
        rw [finRotate_val_eq (by rw [hm_j]; exact (hc1 _).1), finRotate_val_eq (hc1 _).1]; simp [hm_j]
      simp only [c, hi, hj, ↓reduceDIte] at hb
      rw [hrot_i, hrot_j] at hb
      exact Set.disjoint_left.mp (hd1 _ _ hne) ⟨a.cast hm_i, rfl⟩ ⟨b.cast hm_j, hb⟩
    · have hm_i : m i = m1 ⟨i.val, hi⟩ := by simp [m, hi]
      have hm_j : m j = m2 ⟨j.val - r1, by omega⟩ := by simp [m, hj]
      have hrot_i : (finRotate (m i) a).cast hm_i = finRotate (m1 ⟨i.val, hi⟩) (a.cast hm_i) := by
        apply Fin.ext; simp only [Fin.val_cast]
        rw [finRotate_val_eq (by rw [hm_i]; exact (hc1 _).1), finRotate_val_eq (hc1 _).1]; simp [hm_i]
      have hrot_j : (finRotate (m j) b).cast hm_j = finRotate (m2 ⟨j.val - r1, by omega⟩) (b.cast hm_j) := by
        apply Fin.ext; simp only [Fin.val_cast]
        rw [finRotate_val_eq (by rw [hm_j]; exact (hc2 _).1), finRotate_val_eq (hc2 _).1]; simp [hm_j]
      simp only [c, hi, hj, ↓reduceDIte] at hb
      rw [hrot_i, hrot_j] at hb
      have hA1 := (hc1 ⟨i.val, hi⟩).2.2 (a.cast hm_i)
      have hA2 := (hc2 ⟨j.val - r1, by omega⟩).2.2 (b.cast hm_j)
      rcases Prod.mk.inj hb with ⟨h1, h2⟩
      rw [h1, h2] at hA2
      exact hdisj _ _ ⟨hA1, hA2⟩
    · have hm_i : m i = m2 ⟨i.val - r1, by omega⟩ := by simp [m, hi]
      have hm_j : m j = m1 ⟨j.val, hj⟩ := by simp [m, hj]
      have hrot_i : (finRotate (m i) a).cast hm_i = finRotate (m2 ⟨i.val - r1, by omega⟩) (a.cast hm_i) := by
        apply Fin.ext; simp only [Fin.val_cast]
        rw [finRotate_val_eq (by rw [hm_i]; exact (hc2 _).1), finRotate_val_eq (hc2 _).1]; simp [hm_i]
      have hrot_j : (finRotate (m j) b).cast hm_j = finRotate (m1 ⟨j.val, hj⟩) (b.cast hm_j) := by
        apply Fin.ext; simp only [Fin.val_cast]
        rw [finRotate_val_eq (by rw [hm_j]; exact (hc1 _).1), finRotate_val_eq (hc1 _).1]; simp [hm_j]
      simp only [c, hi, hj, ↓reduceDIte] at hb
      rw [hrot_i, hrot_j] at hb
      have hA2 := (hc2 ⟨i.val - r1, by omega⟩).2.2 (a.cast hm_i)
      have hA1 := (hc1 ⟨j.val, hj⟩).2.2 (b.cast hm_j)
      rcases Prod.mk.inj hb with ⟨h1, h2⟩
      rw [h1, h2] at hA1
      exact hdisj _ _ ⟨hA1, hA2⟩
    · have hne : (⟨i.val - r1, by omega⟩ : Fin r2) ≠ ⟨j.val - r1, by omega⟩ := by
        intro heq
        have hv : i.val - r1 = j.val - r1 := congrArg Fin.val heq
        exact hij (Fin.ext (by omega))
      have hm_i : m i = m2 ⟨i.val - r1, by omega⟩ := by simp [m, hi]
      have hm_j : m j = m2 ⟨j.val - r1, by omega⟩ := by simp [m, hj]
      have hrot_i : (finRotate (m i) a).cast hm_i = finRotate (m2 ⟨i.val - r1, by omega⟩) (a.cast hm_i) := by
        apply Fin.ext; simp only [Fin.val_cast]
        rw [finRotate_val_eq (by rw [hm_i]; exact (hc2 _).1), finRotate_val_eq (hc2 _).1]; simp [hm_i]
      have hrot_j : (finRotate (m j) b).cast hm_j = finRotate (m2 ⟨j.val - r1, by omega⟩) (b.cast hm_j) := by
        apply Fin.ext; simp only [Fin.val_cast]
        rw [finRotate_val_eq (by rw [hm_j]; exact (hc2 _).1), finRotate_val_eq (hc2 _).1]; simp [hm_j]
      simp only [c, hi, hj, ↓reduceDIte] at hb
      rw [hrot_i, hrot_j] at hb
      exact Set.disjoint_left.mp (hd2 _ _ hne) ⟨a.cast hm_i, rfl⟩ ⟨b.cast hm_j, hb⟩

private lemma vdisj_to_main_theorem
    (hvdisj : ∀ (V : Type) [Fintype V] [Nonempty V] (A : V → V → Prop) [DecidableRel A] (h : ℕ),
      1 ≤ h → (∀ v, 64 * h - 63 ≤ (Finset.univ.filter (A v)).card) → PacksVDisj A h) :
    wishpool_target_prop := by
  intro V _ _ A _ k
  induction k generalizing A with
  | zero =>
    intro _
    refine ⟨0, by omega, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k ih =>
    intro hdeg
    let h : ℕ := (k + 64) / 64
    have hh1 : 1 ≤ h := by omega
    have hh_le : 64 * h - 63 ≤ k + 1 := by omega
    have hpack : PacksVDisj A h := hvdisj V A h hh1 (fun v => Nat.le_trans hh_le (hdeg v))
    rcases hpack with ⟨m, c, hcyc, hdisj⟩
    let used : V → V → Prop := fun u w =>
      ∃ (i : Fin h) (j : Fin (m i)), c i j = u ∧ c i (finRotate (m i) j) = w
    classical
    let A' : V → V → Prop := fun u w => A u w ∧ ¬ used u w
    have hdeg' : ∀ v, k ≤ (Finset.univ.filter (A' v)).card := by
      intro v
      have hcard_used : (Finset.univ.filter (fun w => A v w ∧ used v w)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro w1 hw1 w2 hw2
        rcases (Finset.mem_filter.mp hw1).2.2 with ⟨i1, j1, rfl, rfl⟩
        rcases (Finset.mem_filter.mp hw2).2.2 with ⟨i2, j2, hv2, rfl⟩
        have hi : i1 = i2 := by
          by_contra hne
          exact Set.disjoint_left.mp (hdisj i1 i2 hne) ⟨j1, rfl⟩ ⟨j2, hv2⟩
        subst hi
        have hj : j1 = j2 := (hcyc i1).2.1 hv2.symm
        subst hj
        rfl
      have hpart : (Finset.univ.filter (A v)).card =
          (Finset.univ.filter (A' v)).card +
          (Finset.univ.filter (fun w => A v w ∧ used v w)).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext w
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, A']
          tauto
        · rw [Finset.disjoint_filter]
          intro w _ h1 h2
          exact h1.2 h2.2
      have hdv := hdeg v
      omega
    rcases ih A' hdeg' with ⟨r', hr', hpack'⟩
    have hpack_used : PacksDirectedCycles used h := by
      apply vdisj_to_arcdisj
      exact ⟨m, c, fun i => ⟨(hcyc i).1, (hcyc i).2.1, fun j => ⟨i, j, rfl, rfl⟩⟩, hdisj⟩
    refine ⟨r' + h, ?_, ?_⟩
    · have hh2 : k + 1 ≤ 64 * h := by omega
      have hsq : (k + 1) ^ 2 ≤ k ^ 2 + 2 * (k + 1) := by
        simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add]
        omega
      omega
    · exact packsDirectedCycles_append hpack' hpack_used
        (fun _ _ h => h.1)
        (fun u w ⟨i, j, hu, hw⟩ => by rw [← hu, ← hw]; exact (hcyc i).2.2 j)
        (fun _ _ ⟨h1, h2⟩ => h1.2 h2)

private lemma list_perm_sum_eq {l1 l2 : List ℕ} (h : l1.Perm l2) : l1.sum = l2.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [List.sum_cons, ih]
  | swap x y l => simp [List.sum_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private def fsum {α : Type} (S : Finset α) (f : α → ℕ) : ℕ :=
  Quot.liftOn (S.val.map f) List.sum (fun _ _ h => list_perm_sum_eq h)

private lemma fsum_empty {α : Type} (f : α → ℕ) : fsum ∅ f = 0 := rfl

private lemma fsum_insert {α : Type} [DecidableEq α] {a : α} {s : Finset α} (ha : a ∉ s) (f : α → ℕ) :
    fsum (insert a s) f = f a + fsum s f := by
  unfold fsum
  rw [Finset.insert_val_of_notMem ha, Multiset.map_cons]
  cases h : s.val.map f using Quot.ind with
  | _ l => rfl

private lemma fsum_union {α : Type} [DecidableEq α] {s t : Finset α} (h : Disjoint s t) (f : α → ℕ) :
    fsum (s ∪ t) f = fsum s f + fsum t f := by
  induction s using Finset.induction_on with
  | empty => simp [fsum_empty]
  | insert a s ha ih =>
    have hst : Disjoint s t := Disjoint.mono_left (Finset.subset_insert a s) h
    have hat : a ∉ t := Finset.disjoint_left.mp h (Finset.mem_insert_self a s)
    have ha' : a ∉ s ∪ t := fun hm => (Finset.mem_union.mp hm).elim ha hat
    rw [Finset.insert_union, fsum_insert ha', fsum_insert ha, ih hst]
    omega

private lemma fsum_le_fsum {α : Type} [DecidableEq α] (s : Finset α) {f g : α → ℕ}
    (h : ∀ x ∈ s, f x ≤ g x) : fsum s f ≤ fsum s g := by
  induction s using Finset.induction_on with
  | empty => simp [fsum_empty]
  | insert a s ha ih =>
    rw [fsum_insert ha, fsum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    omega

private lemma fsum_const {α : Type} [DecidableEq α] (s : Finset α) (c : ℕ) :
    fsum s (fun _ => c) = s.card * c := by
  induction s using Finset.induction_on with
  | empty => simp [fsum_empty]
  | insert a s ha ih =>
    rw [fsum_insert ha, Finset.card_insert_of_notMem ha, ih, Nat.add_mul, Nat.one_mul]
    omega

private lemma fsum_mul_left {α : Type} [DecidableEq α] (s : Finset α) (c : ℕ) (f : α → ℕ) :
    fsum s (fun x => c * f x) = c * fsum s f := by
  induction s using Finset.induction_on with
  | empty => simp [fsum_empty]
  | insert a s ha ih =>
    rw [fsum_insert ha, fsum_insert ha, ih, Nat.mul_add]

private lemma fsum_add {α : Type} [DecidableEq α] (s : Finset α) (f g : α → ℕ) :
    fsum s (fun x => f x + g x) = fsum s f + fsum s g := by
  induction s using Finset.induction_on with
  | empty => simp [fsum_empty]
  | insert a s ha ih =>
    rw [fsum_insert ha, fsum_insert ha, fsum_insert ha, ih]
    omega

private lemma nat_am_gm_2 (x y : ℕ) : 2 * x * y ≤ x ^ 2 + y ^ 2 := by
  by_cases h : x ≤ y
  · obtain ⟨d, rfl⟩ : ∃ d, y = x + d := ⟨y - x, by omega⟩
    have h1 : d * d + 2 * x * (x + d) = x ^ 2 + (x + d) ^ 2 := by
      rw [Nat.mul_assoc]
      simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul]
      have hc : d * x = x * d := Nat.mul_comm _ _
      omega
    omega
  · obtain ⟨d, rfl⟩ : ∃ d, x = y + d := ⟨x - y, by omega⟩
    have h1 : d * d + 2 * (y + d) * y = (y + d) ^ 2 + y ^ 2 := by
      rw [Nat.mul_assoc]
      simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul]
      have hc : d * y = y * d := Nat.mul_comm _ _
      omega
    omega

private lemma exists_min_on_finset {V : Type} [DecidableEq V] (S : Finset V) (f : V → ℕ)
    (hS : S.Nonempty) : ∃ v ∈ S, ∀ u ∈ S, f v ≤ f u := by
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hs : s.Nonempty
    · rcases ih hs with ⟨v, hv, hmin⟩
      by_cases hfa : f a ≤ f v
      · refine ⟨a, Finset.mem_insert_self a s, fun u hu => ?_⟩
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact Nat.le_refl _
        · exact Nat.le_trans hfa (hmin u hu)
      · refine ⟨v, Finset.mem_insert_of_mem hv, fun u hu => ?_⟩
        rcases Finset.mem_insert.mp hu with rfl | hu
        · omega
        · exact hmin u hu
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨a, Finset.mem_singleton_self a, fun u hu => by rw [Finset.mem_singleton.mp hu]⟩

private lemma turan_indep {V : Type} [DecidableEq V]
    (G : V → V → Prop) [DecidableRel G]
    (hsym : ∀ u v, G u v → G v u) (hirr : ∀ v, ¬ G v v) :
    ∀ (S : Finset V), ∃ I : Finset V, I ⊆ S ∧
      (∀ u ∈ I, ∀ v ∈ I, ¬ G u v) ∧
      S.card ^ 2 ≤ I.card * (fsum S (fun v => (S.filter (G v)).card) + S.card) := by
  intro S
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hS : S.Nonempty
    · rcases exists_min_on_finset S (fun v => (S.filter (G v)).card) hS with ⟨v, hvS, hvmin⟩
      let N := insert v (S.filter (G v))
      let d := (S.filter (G v)).card
      have hNsub : N ⊆ S := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hvS
        · exact (Finset.mem_filter.mp hx).1
      have hv_not : v ∉ S.filter (G v) := fun hmem => hirr v (Finset.mem_filter.mp hmem).2
      have hNcard : N.card = d + 1 := Finset.card_insert_of_notMem hv_not
      let S' := S.filter (fun x => x ∉ N)
      have hdisj : Disjoint N S' := by
        rw [Finset.disjoint_left]; intro x hx hx'; exact (Finset.mem_filter.mp hx').2 hx
      have hunion : N ∪ S' = S := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, S']
        exact ⟨fun h => h.elim (fun hx => hNsub hx) (fun hx => hx.1),
          fun hx => by by_cases h : x ∈ N; exact Or.inl h; exact Or.inr ⟨hx, h⟩⟩
      have hcard_part : S.card = N.card + S'.card := by
        rw [← hunion, Finset.card_union_of_disjoint hdisj]
      have hS'lt : S'.card < n := by
        have hpos : 0 < n := by rw [← hn]; exact Finset.card_pos.mpr hS
        omega
      rcases ih S'.card hS'lt S' rfl with ⟨I', hI'sub, hI'ind, hI'bound⟩
      have hEdrop : fsum S' (fun u => (S'.filter (G u)).card) + (d + 1) * d ≤
          fsum S (fun u => (S.filter (G u)).card) := by
        have hsplit : fsum S (fun u => (S.filter (G u)).card) =
            fsum N (fun u => (S.filter (G u)).card) +
            fsum S' (fun u => (S.filter (G u)).card) := by
          have := fsum_union hdisj (fun u => (S.filter (G u)).card)
          rw [hunion] at this
          exact this
        have h1 : (d + 1) * d ≤ fsum N (fun u => (S.filter (G u)).card) := by
          rw [← hNcard, ← fsum_const N d]
          exact fsum_le_fsum N (fun u hu => hvmin u (hNsub hu))
        have h2 : fsum S' (fun u => (S'.filter (G u)).card) ≤
            fsum S' (fun u => (S.filter (G u)).card) :=
          fsum_le_fsum S' (fun u _ =>
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _)))
        omega
      let I := insert v I'
      have hv_notI' : v ∉ I' := fun hmem =>
        (Finset.mem_filter.mp (hI'sub hmem)).2 (Finset.mem_insert_self v _)
      have hIcard : I.card = I'.card + 1 := Finset.card_insert_of_notMem hv_notI'
      refine ⟨I, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hvS
        · exact (Finset.mem_filter.mp (hI'sub hx)).1
      · intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact hirr _ hxy
        · have hyS' := Finset.mem_filter.mp (hI'sub hy')
          exact hyS'.2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hyS'.1, hxy⟩))
        · have hxS' := Finset.mem_filter.mp (hI'sub hx')
          exact hxS'.2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxS'.1, hsym _ _ hxy⟩))
        · exact hI'ind x hx' y hy' hxy
      · set X := fsum S (fun u => (S.filter (G u)).card) + S.card
        set X' := fsum S' (fun u => (S'.filter (G u)).card) + S'.card
        have hXdrop : X' + (d + 1) ^ 2 ≤ X := by
          have : (d + 1) ^ 2 = (d + 1) * d + (d + 1) := by
            simp only [Nat.pow_two, Nat.mul_add, Nat.mul_one]
          omega
        have hgoal : n ^ 2 ≤ (I'.card + 1) * X := by
          by_cases ha : I'.card = 0
          · rw [ha] at hI'bound ⊢
            rw [Nat.zero_mul] at hI'bound
            have hS'0 : S'.card = 0 := (Nat.pow_eq_zero.mp (Nat.eq_zero_of_le_zero hI'bound)).1
            have hnd : n = d + 1 := by omega
            rw [hnd]; omega
          · have ha_pos : 0 < I'.card := Nat.pos_of_ne_zero ha
            have hstep1 : S'.card ^ 2 + I'.card * (d + 1) ^ 2 ≤ I'.card * X := by
              calc S'.card ^ 2 + I'.card * (d + 1) ^ 2
                  ≤ I'.card * X' + I'.card * (d + 1) ^ 2 := Nat.add_le_add_right hI'bound _
                _ = I'.card * (X' + (d + 1) ^ 2) := (Nat.mul_add _ _ _).symm
                _ ≤ I'.card * X := Nat.mul_le_mul_left _ hXdrop
            have hcs : 2 * (I'.card * (d + 1)) * S'.card ≤
                (I'.card * (d + 1)) ^ 2 + S'.card ^ 2 :=
              nat_am_gm_2 (I'.card * (d + 1)) S'.card
            have hmul : I'.card * n ^ 2 ≤ I'.card * ((I'.card + 1) * X) := by
              have hn_eq : n = S'.card + (d + 1) := by omega
              set e := d + 1
              have hlhs : I'.card * n ^ 2 =
                  I'.card * S'.card ^ 2 + 2 * (I'.card * e) * S'.card + I'.card * e ^ 2 := by
                rw [hn_eq]
                simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
                have hc1 : S'.card * e = e * S'.card := Nat.mul_comm _ _
                have hc2 : 2 * (I'.card * (e * S'.card)) =
                    I'.card * (e * S'.card) + I'.card * (e * S'.card) := by omega
                rw [hc1, hc2]
                omega
              have hrhs : (I'.card + 1) * (S'.card ^ 2 + I'.card * e ^ 2) =
                  I'.card * S'.card ^ 2 + ((I'.card * e) ^ 2 + S'.card ^ 2) + I'.card * e ^ 2 := by
                simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
                have hc : e * (I'.card * e) = I'.card * (e * e) := by
                  rw [← Nat.mul_assoc, Nat.mul_comm e I'.card, Nat.mul_assoc]
                rw [hc]
                omega
              have hstep2 : I'.card * n ^ 2 ≤
                  (I'.card + 1) * (S'.card ^ 2 + I'.card * (d + 1) ^ 2) := by
                rw [hlhs, hrhs]; omega
              have hstep3 : (I'.card + 1) * (S'.card ^ 2 + I'.card * (d + 1) ^ 2) ≤
                  (I'.card + 1) * (I'.card * X) := Nat.mul_le_mul_left _ hstep1
              have hstep4 : (I'.card + 1) * (I'.card * X) = I'.card * ((I'.card + 1) * X) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (I'.card + 1) I'.card, Nat.mul_assoc]
              omega
            exact Nat.le_of_mul_le_mul_left hmul ha_pos
        rw [hIcard]
        simpa only [X, hn] using hgoal
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      exact ⟨∅, Finset.Subset.refl _, fun _ h => (Finset.notMem_empty _ h).elim, by simp [← hn]⟩

private lemma fin_sub_equiv {n : ℕ} (_hn : 2 ≤ n) (u : Fin n) :
    Nonempty ({x : Fin n // x ≠ u} ≃ Fin (n - 1)) := by
  refine ⟨{
    toFun := fun x =>
      if h : x.val.val < u.val then ⟨x.val.val, by omega⟩
      else ⟨x.val.val - 1, by
        have hne : x.val.val ≠ u.val := fun heq => x.property (Fin.ext heq)
        have := x.val.isLt; omega⟩
    invFun := fun y =>
      if h : y.val < u.val then ⟨⟨y.val, by omega⟩, fun heq => by have h1 := congrArg Fin.val heq; dsimp only at h1; omega⟩
      else ⟨⟨y.val + 1, by omega⟩, fun heq => by have h1 := congrArg Fin.val heq; dsimp only at h1; omega⟩
    left_inv := fun x => by
      have hne : x.val.val ≠ u.val := fun heq => x.property (Fin.ext heq)
      by_cases h : x.val.val < u.val
      · simp only [h, ↓reduceDIte]
      · have h2 : ¬(x.val.val - 1 < u.val) := by omega
        simp only [h, h2, ↓reduceDIte]
        apply Subtype.ext; apply Fin.ext; dsimp only; omega
    right_inv := fun y => by
      by_cases h : y.val < u.val
      · simp only [h, ↓reduceDIte]
      · have h2 : ¬(y.val + 1 < u.val) := by omega
        simp only [h, h2, ↓reduceDIte]
        apply Fin.ext; dsimp only; omega
  }⟩

private lemma finset_inj_fin {α : Type*} [DecidableEq α] (s : Finset α) :
    ∃ f : Fin s.card → α, Function.Injective f ∧ ∀ i, f i ∈ s := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | @insert a s ha ih =>
    obtain ⟨f, hfinj, hfmem⟩ := ih
    have hcard : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
    refine ⟨fun i => if h : i.val < s.card then f ⟨i.val, h⟩ else a, ?_, ?_⟩
    · intro i j hij
      by_cases hi : i.val < s.card <;> by_cases hj : j.val < s.card
      · simp only [hi, hj, ↓reduceDIte] at hij
        have h1 := hfinj hij; have h2 := congrArg Fin.val h1; exact Fin.ext h2
      · simp only [hi, hj, ↓reduceDIte] at hij
        exact absurd (hij ▸ hfmem ⟨i.val, hi⟩) ha
      · simp only [hi, hj, ↓reduceDIte] at hij
        exact absurd (hij.symm ▸ hfmem ⟨j.val, hj⟩) ha
      · apply Fin.ext; omega
    · intro i
      by_cases hi : i.val < s.card
      · simp only [hi, ↓reduceDIte]; exact Finset.mem_insert_of_mem (hfmem ⟨i.val, hi⟩)
      · simp only [hi, ↓reduceDIte]; exact Finset.mem_insert_self a s

private lemma insert_u_into_cycle {n L : ℕ} (hL : 0 < L)
    (A : Fin n → Fin n → Prop) (u v : Fin n) (huv : A u v)
    (c : Fin L → {x : Fin n // x ≠ u}) (hinj : Function.Injective c)
    (hadj : ∀ j, A (c j).1 (c (finRotate L j)).1 ∨ ((c (finRotate L j)).1 = v ∧ A (c j).1 u)) :
    ∃ (L' : ℕ) (c' : Fin L' → Fin n),
      0 < L' ∧ Function.Injective c' ∧
      (∀ j, A (c' j) (c' (finRotate L' j))) ∧
      (∀ x ∈ Set.range c', x ∈ Set.range (fun j => (c j).1) ∨ (x = u ∧ v ∈ Set.range (fun j => (c j).1))) := by
  by_cases hall : ∀ j, A (c j).1 (c (finRotate L j)).1
  · refine ⟨L, fun j => (c j).1, hL, fun a b h => hinj (Subtype.ext h), hall, ?_⟩
    rintro x ⟨j, rfl⟩
    exact Or.inl ⟨j, rfl⟩
  · push Not at hall
    rcases hall with ⟨j0, hj0⟩
    have hbad : (c (finRotate L j0)).1 = v ∧ A (c j0).1 u := (hadj j0).resolve_left hj0
    rcases hbad with ⟨hv_eq, hju⟩
    have hother : ∀ j : Fin L, j ≠ j0 → A (c j).1 (c (finRotate L j)).1 := by
      intro j hne
      rcases hadj j with h | ⟨hvj, _⟩
      · exact h
      · exfalso
        have h1 : c (finRotate L j) = c (finRotate L j0) := Subtype.ext (hvj.trans hv_eq.symm)
        exact hne ((finRotate L).injective (hinj h1))
    let shift : Fin L → Fin L := fun j => ⟨((finRotate L j0).val + j.val) % L, Nat.mod_lt _ hL⟩
    have hshift_inj : Function.Injective shift := by
      intro a b hab
      have hv : ((finRotate L j0).val + a.val) % L = ((finRotate L j0).val + b.val) % L :=
        congrArg Fin.val hab
      have ha : a.val < L := a.isLt
      have hb : b.val < L := b.isLt
      have hr : (finRotate L j0).val < L := (finRotate L j0).isLt
      apply Fin.ext
      by_cases h1 : (finRotate L j0).val + a.val < L <;> by_cases h2 : (finRotate L j0).val + b.val < L
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hv; omega
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hv; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hshift_0 : shift ⟨0, hL⟩ = finRotate L j0 := by
      apply Fin.ext
      change ((finRotate L j0).val + 0) % L = (finRotate L j0).val
      rw [Nat.add_zero]
      exact Nat.mod_eq_of_lt (finRotate L j0).isLt
    have hrot_mod : ∀ x : Fin L, (finRotate L x).val = (x.val + 1) % L := by
      intro x
      rw [finRotate_val_eq hL x]
      have hx := x.isLt
      split_ifs with h
      · exact (Nat.mod_eq_of_lt h).symm
      · have : x.val + 1 = L := by omega
        rw [this, Nat.mod_self]
    have hshift_step : ∀ j : Fin L, finRotate L (shift j) = shift (finRotate L j) := by
      intro j
      apply Fin.ext
      rw [hrot_mod (shift j)]
      dsimp only [shift]
      rw [hrot_mod j, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    have hshift_last : shift ⟨L - 1, by omega⟩ = j0 := by
      have h1 : finRotate L (shift ⟨L - 1, by omega⟩) = finRotate L j0 := by
        rw [hshift_step]
        have hrot_last : finRotate L ⟨L - 1, by omega⟩ = ⟨0, hL⟩ := by
          apply Fin.ext; rw [finRotate_val_eq hL]; simp; omega
        rw [hrot_last, hshift_0]
      exact (finRotate L).injective h1
    let c' : Fin (L + 1) → Fin n := fun j =>
      if hj : j.val < L then (c (shift ⟨j.val, hj⟩)).1 else u
    refine ⟨L + 1, c', by omega, ?_, ?_, ?_⟩
    · intro a b hab
      by_cases ha : a.val < L <;> by_cases hb : b.val < L
      · simp only [c', ha, hb, ↓reduceDIte] at hab
        have h1 := hshift_inj (hinj (Subtype.ext hab))
        exact Fin.ext (by simpa using congrArg Fin.val h1)
      · simp only [c', ha, hb, ↓reduceDIte] at hab
        exact absurd hab (c (shift ⟨a.val, ha⟩)).2
      · simp only [c', ha, hb, ↓reduceDIte] at hab
        exact absurd hab.symm (c (shift ⟨b.val, hb⟩)).2
      · apply Fin.ext; omega
    · intro j
      have hrot := finRotate_val_eq (by omega : 0 < L + 1) j
      have hj : j.val < L + 1 := j.isLt
      by_cases h1 : j.val + 1 < L
      · have hjL : j.val < L := by omega
        have hrot_val : (finRotate (L + 1) j).val = j.val + 1 := by
          rw [hrot]; split_ifs <;> omega
        have hrotL : (finRotate (L + 1) j).val < L := by omega
        simp only [c', hjL, hrotL, ↓reduceDIte]
        have hne_j0 : shift ⟨j.val, hjL⟩ ≠ j0 := by
          rw [← hshift_last]
          intro heq
          have := congrArg Fin.val (hshift_inj heq)
          dsimp at this; omega
        have hstep : shift ⟨(finRotate (L + 1) j).val, hrotL⟩ = finRotate L (shift ⟨j.val, hjL⟩) := by
          rw [hshift_step]
          congr 1
          apply Fin.ext
          rw [finRotate_val_eq hL ⟨j.val, hjL⟩, hrot_val]
          simp [h1]
        rw [hstep]
        exact hother _ hne_j0
      · by_cases h2 : j.val < L
        · have hj_last : j.val = L - 1 := by omega
          have hrot_val : (finRotate (L + 1) j).val = L := by
            rw [hrot]; split_ifs <;> omega
          have hrot_notL : ¬ ((finRotate (L + 1) j).val < L) := by omega
          simp only [c', h2, hrot_notL, ↓reduceDIte]
          have hjeq : (⟨j.val, h2⟩ : Fin L) = ⟨L - 1, by omega⟩ := Fin.ext hj_last
          rw [hjeq, hshift_last]
          exact hju
        · have hj_L : j.val = L := by omega
          have hrot_val : (finRotate (L + 1) j).val = 0 := by
            rw [hrot]; split_ifs <;> omega
          have hrotL : (finRotate (L + 1) j).val < L := by omega
          simp only [c', h2, hrotL, ↓reduceDIte]
          have h0eq : (⟨(finRotate (L + 1) j).val, hrotL⟩ : Fin L) = ⟨0, hL⟩ := Fin.ext hrot_val
          rw [h0eq, hshift_0, hv_eq]
          exact huv
    · rintro x ⟨j, rfl⟩
      by_cases hj : j.val < L
      · simp only [c', hj, ↓reduceDIte]
        exact Or.inl ⟨shift ⟨j.val, hj⟩, rfl⟩
      · simp only [c', hj, ↓reduceDIte]
        exact Or.inr ⟨trivial, finRotate L j0, hv_eq⟩

private def HasCE (k r : ℕ) : Prop :=
  ∃ (n : ℕ), 0 < n ∧ ∃ (A : Fin n → Fin n → Prop),
    (∀ v, r ≤ (letI := Classical.decRel A; (Finset.univ.filter (A v)).card)) ∧
    ¬ PacksVDisj A (k + 1)

private lemma min_ce_props (k r : ℕ) (_hk : 1 ≤ k) (hr : 2 ≤ r)
    (hih : ∀ (m : ℕ), 0 < m → ∀ (B : Fin m → Fin m → Prop) [DecidableRel B],
      (∀ v, r - 1 ≤ (Finset.univ.filter (B v)).card) → PacksVDisj B k)
    (hce : HasCE k r) :
    ∃ (n : ℕ) (_ : 0 < n) (A : Fin n → Fin n → Prop) (_ : DecidableRel A),
      (∀ v, (Finset.univ.filter (A v)).card = r) ∧
      (∀ v, ¬ A v v) ∧
      r + 1 ≤ n ∧
      n ≤ k * (r * (r - 1) + 1) ∧
      ¬ PacksVDisj A (k + 1) := by
  classical
  have hex_n : ∃ n : ℕ, 0 < n ∧ ∃ (A : Fin n → Fin n → Prop),
      (∀ v, r ≤ (Finset.univ.filter (A v)).card) ∧ ¬ PacksVDisj A (k + 1) := by
    rcases hce with ⟨n, hn, A, hd, hno⟩
    exact ⟨n, hn, A, fun v => by convert hd v, hno⟩
  let n := Nat.find hex_n
  have hn_spec := Nat.find_spec hex_n
  have hn_pos : 0 < n := hn_spec.1
  have hex_e : ∃ e : ℕ, ∃ (A : Fin n → Fin n → Prop),
      fsum Finset.univ (fun v => (Finset.univ.filter (A v)).card) = e ∧
      (∀ v, r ≤ (Finset.univ.filter (A v)).card) ∧ ¬ PacksVDisj A (k + 1) := by
    rcases hn_spec.2 with ⟨A, hd, hno⟩
    exact ⟨_, A, rfl, hd, hno⟩
  let e := Nat.find hex_e
  rcases Nat.find_spec hex_e with ⟨A, hA_e, hA_deg, hA_no⟩
  -- 1. Exact outdegree r
  have hA_exact : ∀ v, (Finset.univ.filter (A v)).card = r := by
    intro v
    by_contra hne
    have hgt : r < (Finset.univ.filter (A v)).card := Nat.lt_of_le_of_ne (hA_deg v) (Ne.symm hne)
    have hnonempty : (Finset.univ.filter (A v)).Nonempty := Finset.card_pos.mp (by omega)
    rcases hnonempty with ⟨w, hw⟩
    have hAvw : A v w := (Finset.mem_filter.mp hw).2
    let A1 : Fin n → Fin n → Prop := fun x y => A x y ∧ ¬ (x = v ∧ y = w)
    have hdeg1 : ∀ x, r ≤ (Finset.univ.filter (A1 x)).card := by
      intro x
      by_cases hxv : x = v
      · subst hxv
        have hsub : Finset.univ.filter (A1 x) = (Finset.univ.filter (A x)).erase w := by
          ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, A1]
          tauto
        rw [hsub, Finset.card_erase_of_mem hw]
        omega
      · have heq : Finset.univ.filter (A1 x) = Finset.univ.filter (A x) := by
          ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, A1, hxv, false_and,
            not_false_eq_true, and_true]
        rw [heq]; exact hA_deg x
    have hno1 : ¬ PacksVDisj A1 (k + 1) := by
      intro hpack
      apply hA_no
      exact packsVDisj_equiv (Equiv.refl _) (fun _ _ h => h.1) hpack
    have hlt_e : fsum Finset.univ (fun x => (Finset.univ.filter (A1 x)).card) < e := by
      dsimp only [e]
      rw [← hA_e]
      have hv_in : v ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ v
      have hsplit1 : fsum Finset.univ (fun x => (Finset.univ.filter (A1 x)).card) =
          (Finset.univ.filter (A1 v)).card +
          fsum ((Finset.univ : Finset (Fin n)).erase v) (fun x => (Finset.univ.filter (A1 x)).card) := by
        have := fsum_insert (Finset.notMem_erase v Finset.univ)
          (fun x => (Finset.univ.filter (A1 x)).card)
        rw [Finset.insert_erase hv_in] at this; exact this
      have hsplit2 : fsum Finset.univ (fun x => (Finset.univ.filter (A x)).card) =
          (Finset.univ.filter (A v)).card +
          fsum ((Finset.univ : Finset (Fin n)).erase v) (fun x => (Finset.univ.filter (A x)).card) := by
        have := fsum_insert (Finset.notMem_erase v Finset.univ)
          (fun x => (Finset.univ.filter (A x)).card)
        rw [Finset.insert_erase hv_in] at this; exact this
      have hv_drop : (Finset.univ.filter (A1 v)).card < (Finset.univ.filter (A v)).card := by
        have hsub : Finset.univ.filter (A1 v) = (Finset.univ.filter (A v)).erase w := by
          ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, A1]
          tauto
        rw [hsub, Finset.card_erase_of_mem hw]; omega
      have hrest : fsum ((Finset.univ : Finset (Fin n)).erase v) (fun x => (Finset.univ.filter (A1 x)).card) ≤
          fsum ((Finset.univ : Finset (Fin n)).erase v) (fun x => (Finset.univ.filter (A x)).card) :=
        fsum_le_fsum _ (fun x _ => Finset.card_le_card (fun y hy =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.1⟩))
      omega
    refine Nat.find_min hex_e hlt_e ⟨A1, ?_, fun x => ?_, hno1⟩
    · congr 1; ext x; congr 1; exact Finset.ext (fun y => by simp)
    · convert hdeg1 x
  -- n >= 2 since r >= 2
  have hn2 : 2 ≤ n := by
    have h0 : r ≤ (Finset.univ.filter (A ⟨0, hn_pos⟩)).card := hA_deg ⟨0, hn_pos⟩
    have hle : (Finset.univ.filter (A ⟨0, hn_pos⟩)).card ≤ n := by
      have := Finset.card_le_card (Finset.filter_subset (A ⟨0, hn_pos⟩) Finset.univ)
      simpa using this
    omega
  -- 2. No self-loops
  have hA_loopless : ∀ v, ¬ A v v := by
    intro v hvv
    rcases fin_sub_equiv hn2 v with ⟨eqv⟩
    let B : Fin (n - 1) → Fin (n - 1) → Prop := fun x y => A (eqv.symm x).1 (eqv.symm y).1
    have hB_deg : ∀ x, r - 1 ≤ (Finset.univ.filter (B x)).card := by
      intro x
      let u := (eqv.symm x).1
      have hsub : ((Finset.univ.filter (A u)).erase v).card ≤ (Finset.univ.filter (B x)).card := by
        let f : Fin n → Fin (n - 1) := fun w => if hw : w = v then ⟨0, by omega⟩ else eqv ⟨w, hw⟩
        have hinj_on : Set.InjOn f ((Finset.univ.filter (A u)).erase v : Set (Fin n)) := by
          intro a ha b hb hab
          have ha' : a ≠ v := (Finset.mem_erase.mp ha).1
          have hb' : b ≠ v := (Finset.mem_erase.mp hb).1
          simp only [f, ha', hb', ↓reduceDIte] at hab
          exact congrArg Subtype.val (eqv.injective hab)
        have himg : ((Finset.univ.filter (A u)).erase v).image f ⊆ Finset.univ.filter (B x) := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
          have hwne : w ≠ v := (Finset.mem_erase.mp hw).1
          have hAuw : A u w := (Finset.mem_filter.mp (Finset.mem_erase.mp hw).2).2
          simp only [f, hwne, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and, B]
          simpa using hAuw
        calc ((Finset.univ.filter (A u)).erase v).card
            = (((Finset.univ.filter (A u)).erase v).image f).card :=
              (Finset.card_image_of_injOn hinj_on).symm
          _ ≤ (Finset.univ.filter (B x)).card := Finset.card_le_card himg
      have herase : r - 1 ≤ ((Finset.univ.filter (A u)).erase v).card := by
        have := Finset.pred_card_le_card_erase (s := Finset.univ.filter (A u)) (a := v)
        have hdu := hA_exact u
        omega
      omega
    have hBk : PacksVDisj B k := hih (n - 1) (by omega) B hB_deg
    rcases hBk with ⟨mk, ck, hcyck, hdisjk⟩
    apply hA_no
    let m' : Fin (k + 1) → ℕ := fun i => if hi : i.val < k then mk ⟨i.val, hi⟩ else 1
    let c' : ∀ i : Fin (k + 1), Fin (m' i) → Fin n := fun i =>
      if hi : i.val < k then
        fun j => (eqv.symm (ck ⟨i.val, hi⟩ (j.cast (by simp [m', hi])))).1
      else fun _ => v
    refine ⟨m', c', ?_, ?_⟩
    · intro i
      by_cases hi : i.val < k
      · have hmi : m' i = mk ⟨i.val, hi⟩ := by simp [m', hi]
        rcases hcyck ⟨i.val, hi⟩ with ⟨hm1, hinj1, hadj1⟩
        refine ⟨by rw [hmi]; exact hm1, ?_, ?_⟩
        · intro a b hab
          simp only [c', hi, ↓reduceDIte] at hab
          exact Fin.ext (by simpa using congrArg Fin.val (hinj1 (eqv.symm.injective (Subtype.ext hab))))
        · intro j
          simp only [c', hi, ↓reduceDIte]
          have hrot : (finRotate (m' i) j).cast hmi = finRotate (mk ⟨i.val, hi⟩) (j.cast hmi) := by
            apply Fin.ext; simp only [Fin.val_cast]
            rw [finRotate_val_eq (by rw [hmi]; exact hm1), finRotate_val_eq hm1]; simp [hmi]
          rw [hrot]
          exact hadj1 _
      · have hmi : m' i = 1 := by simp [m', hi]
        refine ⟨by rw [hmi]; omega, ?_, ?_⟩
        · intro a b _
          apply Fin.ext; have ha := a.isLt; have hb := b.isLt; omega
        · intro j
          simp only [c', hi, ↓reduceDIte]; exact hvv
    · intro i j hij
      rw [Set.disjoint_left]
      intro w hw1 hw2
      rcases hw1 with ⟨a, rfl⟩
      rcases hw2 with ⟨b, hb⟩
      by_cases hi : i.val < k <;> by_cases hj : j.val < k
      · have hne : (⟨i.val, hi⟩ : Fin k) ≠ ⟨j.val, hj⟩ := fun h =>
          hij (Fin.ext (by simpa using congrArg Fin.val h))
        simp only [c', hi, hj, ↓reduceDIte] at hb
        exact Set.disjoint_left.mp (hdisjk _ _ hne) ⟨_, rfl⟩ ⟨_, eqv.symm.injective (Subtype.ext hb)⟩
      · simp only [c', hi, hj, ↓reduceDIte] at hb
        exact (eqv.symm _).2 hb.symm
      · simp only [c', hi, hj, ↓reduceDIte] at hb
        exact (eqv.symm _).2 hb
      · exact hij (Fin.ext (by omega))
  -- 3. n >= r + 1
  have hn_ge : r + 1 ≤ n := by
    let v0 : Fin n := ⟨0, hn_pos⟩
    have hnot : v0 ∉ Finset.univ.filter (A v0) := fun hm => hA_loopless v0 (Finset.mem_filter.mp hm).2
    have hle : (insert v0 (Finset.univ.filter (A v0))).card ≤ n := by
      have := Finset.card_le_card (Finset.subset_univ (insert v0 (Finset.univ.filter (A v0))))
      simpa using this
    rw [Finset.card_insert_of_notMem hnot, hA_exact v0] at hle
    exact hle
  -- 4. Every vertex has indegree >= 1
  have hA_indeg : ∀ v, ∃ u, A u v := by
    intro v
    by_contra hnone
    push Not at hnone
    rcases fin_sub_equiv hn2 v with ⟨eqv⟩
    let B : Fin (n - 1) → Fin (n - 1) → Prop := fun x y => A (eqv.symm x).1 (eqv.symm y).1
    have hB_deg : ∀ x, r ≤ (Finset.univ.filter (B x)).card := by
      intro x
      let u := (eqv.symm x).1
      let f : Fin n → Fin (n - 1) := fun w => if hw : w = v then ⟨0, by omega⟩ else eqv ⟨w, hw⟩
      have hinj_on : Set.InjOn f (Finset.univ.filter (A u) : Set (Fin n)) := by
        intro a ha b hb hab
        have ha' : a ≠ v := fun h => by subst h; exact hnone u (Finset.mem_filter.mp ha).2
        have hb' : b ≠ v := fun h => by subst h; exact hnone u (Finset.mem_filter.mp hb).2
        simp only [f, ha', hb', ↓reduceDIte] at hab
        exact congrArg Subtype.val (eqv.injective hab)
      have himg : (Finset.univ.filter (A u)).image f ⊆ Finset.univ.filter (B x) := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
        have hAuw : A u w := (Finset.mem_filter.mp hw).2
        have hwne : w ≠ v := fun h => by subst h; exact hnone u hAuw
        simp only [f, hwne, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and, B]
        simpa using hAuw
      calc r = (Finset.univ.filter (A u)).card := (hA_exact u).symm
        _ = ((Finset.univ.filter (A u)).image f).card := (Finset.card_image_of_injOn hinj_on).symm
        _ ≤ (Finset.univ.filter (B x)).card := Finset.card_le_card himg
    have hBno : ¬ PacksVDisj B (k + 1) := by
      intro hpack
      apply hA_no
      rcases hpack with ⟨m, c, hcyc, hdisj⟩
      refine ⟨m, fun i j => (eqv.symm (c i j)).1, fun i => ?_, fun i j hij => ?_⟩
      · rcases hcyc i with ⟨hm, hinj, hadj⟩
        exact ⟨hm, fun a b h => hinj (eqv.symm.injective (Subtype.ext h)), hadj⟩
      · rw [Set.disjoint_left]
        rintro w ⟨a, rfl⟩ ⟨b, hb⟩
        exact Set.disjoint_left.mp (hdisj i j hij) ⟨a, rfl⟩ ⟨b, eqv.symm.injective (Subtype.ext hb)⟩
    exact Nat.find_min hex_n (by omega : n - 1 < n) ⟨by omega, B, hB_deg, hBno⟩
  -- 5. Claim 1: Every in-neighborhood N^-(v) induces a directed cycle
  have hClaim1 : ∀ v : Fin n, PacksVDisj (fun (x y : {u : Fin n // A u v}) => A x.1 y.1) 1 := by
    intro v
    by_contra hno_in
    rcases hA_indeg v with ⟨u0, hu0⟩
    have : Nonempty {u : Fin n // A u v} := ⟨⟨u0, hu0⟩⟩
    rcases has_source_of_no_cycle (fun (x y : {u : Fin n // A u v}) => A x.1 y.1) hno_in with ⟨⟨u, huv⟩, hsrc⟩
    have huv_ne : u ≠ v := fun h => by subst h; exact hA_loopless u huv
    rcases fin_sub_equiv hn2 u with ⟨eqv⟩
    let A' : {x : Fin n // x ≠ u} → {x : Fin n // x ≠ u} → Prop :=
      fun x y => A x.1 y.1 ∨ (y.1 = v ∧ A x.1 u)
    let B : Fin (n - 1) → Fin (n - 1) → Prop := fun x y => A' (eqv.symm x) (eqv.symm y)
    have hB_deg : ∀ x, r ≤ (Finset.univ.filter (B x)).card := by
      intro x
      let z := eqv.symm x
      have hcard_eq : (Finset.univ.filter (B x)).card = (Finset.univ.filter (A' z)).card := by
        refine Finset.card_bij (fun y _ => eqv.symm y) (fun y hy => ?_) (fun _ _ _ _ h => eqv.symm.injective h)
          (fun y hy => ⟨eqv y, ?_, by simp⟩)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, B]
          simpa using (Finset.mem_filter.mp hy).2
      rw [hcard_eq]
      by_cases hzu : A z.1 u
      · have hnot_v : ¬ A z.1 v := fun hzv => hsrc ⟨z.1, hzv⟩ hzu
        let f : Fin n → {w : Fin n // w ≠ u} := fun w =>
          if hw : w = u then ⟨v, huv_ne.symm⟩ else ⟨w, hw⟩
        have hinj_on : Set.InjOn f (Finset.univ.filter (A z.1) : Set (Fin n)) := by
          intro a ha b hb hab
          by_cases ha' : a = u <;> by_cases hb' : b = u
          · rw [ha', hb']
          · simp only [f, ha', hb', ↓reduceDIte] at hab
            have hbv : b = v := (congrArg Subtype.val hab).symm
            subst hbv; exact absurd (Finset.mem_filter.mp hb).2 hnot_v
          · simp only [f, ha', hb', ↓reduceDIte] at hab
            have hav : a = v := congrArg Subtype.val hab
            subst hav; exact absurd (Finset.mem_filter.mp ha).2 hnot_v
          · simp only [f, ha', hb', ↓reduceDIte] at hab
            exact congrArg Subtype.val hab
        have himg : (Finset.univ.filter (A z.1)).image f ⊆ Finset.univ.filter (A' z) := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
          by_cases hwu : w = u
          · simp only [f, hwu, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and, A']
            exact Or.inr hzu
          · simp only [f, hwu, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and, A']
            exact Or.inl (Finset.mem_filter.mp hw).2
        calc r = (Finset.univ.filter (A z.1)).card := (hA_exact z.1).symm
          _ = ((Finset.univ.filter (A z.1)).image f).card := (Finset.card_image_of_injOn hinj_on).symm
          _ ≤ (Finset.univ.filter (A' z)).card := Finset.card_le_card himg
      · let f : Fin n → {w : Fin n // w ≠ u} := fun w =>
          if hw : w = u then ⟨v, huv_ne.symm⟩ else ⟨w, hw⟩
        have hinj_on : Set.InjOn f (Finset.univ.filter (A z.1) : Set (Fin n)) := by
          intro a ha b hb hab
          have ha' : a ≠ u := fun h => by subst h; exact hzu (Finset.mem_filter.mp ha).2
          have hb' : b ≠ u := fun h => by subst h; exact hzu (Finset.mem_filter.mp hb).2
          simp only [f, ha', hb', ↓reduceDIte] at hab
          exact congrArg Subtype.val hab
        have himg : (Finset.univ.filter (A z.1)).image f ⊆ Finset.univ.filter (A' z) := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
          have hAw : A z.1 w := (Finset.mem_filter.mp hw).2
          have hwu : w ≠ u := fun h => by subst h; exact hzu hAw
          simp only [f, hwu, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and, A']
          exact Or.inl hAw
        calc r = (Finset.univ.filter (A z.1)).card := (hA_exact z.1).symm
          _ = ((Finset.univ.filter (A z.1)).image f).card := (Finset.card_image_of_injOn hinj_on).symm
          _ ≤ (Finset.univ.filter (A' z)).card := Finset.card_le_card himg
    have hBpack : PacksVDisj B (k + 1) := by
      by_contra hBno
      exact Nat.find_min hex_n (by omega : n - 1 < n) ⟨by omega, B, fun x => by convert hB_deg x, hBno⟩
    have hA'pack : PacksVDisj A' (k + 1) :=
      packsVDisj_equiv eqv.symm (fun _ _ h => h) hBpack
    rcases hA'pack with ⟨m', c', hcyc', hdisj'⟩
    have hlift : ∀ i : Fin (k + 1), ∃ (L : ℕ) (ci : Fin L → Fin n),
        0 < L ∧ Function.Injective ci ∧ (∀ j, A (ci j) (ci (finRotate L j))) ∧
        (∀ x ∈ Set.range ci, x ∈ Set.range (fun j => (c' i j).1) ∨
          (x = u ∧ v ∈ Set.range (fun j => (c' i j).1))) := fun i =>
      insert_u_into_cycle (hcyc' i).1 A u v huv (c' i) (hcyc' i).2.1 (hcyc' i).2.2
    choose mL cL hLpos hLinj hLadj hLrng using hlift
    apply hA_no
    refine ⟨mL, cL, fun i => ⟨hLpos i, hLinj i, hLadj i⟩, fun i j hij => ?_⟩
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases hLrng i x hxi with hxi' | ⟨rfl, hvi⟩ <;> rcases hLrng j x hxj with hxj' | ⟨hxj_u, hvj⟩
    · rcases hxi' with ⟨a, rfl⟩
      rcases hxj' with ⟨b, hb⟩
      exact Set.disjoint_left.mp (hdisj' i j hij) ⟨a, rfl⟩ ⟨b, Subtype.ext hb⟩
    · rcases hxi' with ⟨a, ha⟩
      exact (c' i a).2 (ha.trans hxj_u)
    · rcases hxj' with ⟨b, hb⟩
      exact (c' j b).2 hb
    · rcases hvi with ⟨a, ha⟩
      rcases hvj with ⟨b, hb⟩
      exact Set.disjoint_left.mp (hdisj' i j hij) ⟨a, rfl⟩ ⟨b, Subtype.ext (hb.trans ha.symm)⟩
  -- 6. Claim 2: n <= k * (r * (r - 1) + 1)
  let G : Fin n → Fin n → Prop := fun x y => x ≠ y ∧ ∃ z : Fin n, A z x ∧ A z y
  have hGsym : ∀ x y, G x y → G y x := fun _ _ ⟨hne, z, h1, h2⟩ => ⟨hne.symm, z, h2, h1⟩
  have hGirr : ∀ x, ¬ G x x := fun _ ⟨hne, _⟩ => hne rfl
  rcases turan_indep G hGsym hGirr Finset.univ with ⟨I, _, hIind, hIbound⟩
  have hIcard_le : I.card ≤ k := by
    by_contra hgt
    have hge : k + 1 ≤ I.card := by omega
    obtain ⟨fI, hfI_inj, hfI_mem⟩ := finset_inj_fin I
    let uI : Fin (k + 1) → Fin n := fun i => fI ⟨i.val, by omega⟩
    have huI_mem : ∀ i, uI i ∈ I := fun i => hfI_mem ⟨i.val, by omega⟩
    have huI_inj : Function.Injective uI := fun a b hab => by
      have h1 := hfI_inj hab
      have h2 := congrArg Fin.val h1
      exact Fin.ext h2
    have hcycs : ∀ i : Fin (k + 1), ∃ (L : ℕ) (ci : Fin L → Fin n),
        0 < L ∧ Function.Injective ci ∧ (∀ j, A (ci j) (ci (finRotate L j))) ∧
        (∀ j, A (ci j) (uI i)) := by
      intro i
      rcases hClaim1 (uI i) with ⟨mi, ci, hci, _⟩
      rcases hci 0 with ⟨hpos, hinj, hadj⟩
      exact ⟨mi 0, fun j => (ci 0 j).1, hpos, fun a b h => hinj (Subtype.ext h), hadj, fun j => (ci 0 j).2⟩
    choose mI cI hmI hinjI hadjI hinI using hcycs
    apply hA_no
    refine ⟨mI, cI, fun i => ⟨hmI i, hinjI i, hadjI i⟩, fun i j hij => ?_⟩
    rw [Set.disjoint_left]
    rintro z ⟨a, rfl⟩ ⟨b, hb⟩
    have h1 : A (cI i a) (uI i) := hinI i a
    have h2 : A (cI i a) (uI j) := by rw [← hb]; exact hinI j b
    exact hIind (uI i) (huI_mem i) (uI j) (huI_mem j) ⟨fun heq => hij (huI_inj heq), cI i a, h1, h2⟩
  -- Bound fsum univ (fun x => (univ.filter (G x)).card) <= n * (r * (r - 1))
  have hEbound : fsum (Finset.univ : Finset (Fin n)) (fun x => (Finset.univ.filter (G x)).card) ≤
      n * (r * (r - 1)) := by
    have h1 : ∀ x : Fin n, (Finset.univ.filter (G x)).card ≤
        fsum (Finset.univ : Finset (Fin n)) (fun z => (Finset.univ.filter (fun y => x ≠ y ∧ A z x ∧ A z y)).card) := by
      intro x
      have hsub : Finset.univ.filter (G x) ⊆ Finset.univ := Finset.subset_univ _
      -- Each y with G x y has at least one z with A z x ∧ A z y, so indicator 1 <= sum_z indicator(z)
      have hstep : ∀ (S : Finset (Fin n)), (S.filter (G x)).card ≤
          fsum (Finset.univ : Finset (Fin n)) (fun z => (S.filter (fun y => x ≠ y ∧ A z x ∧ A z y)).card) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp [fsum_const]
        | insert a s ha ih =>
          by_cases hGa : G x a
          · rcases hGa with ⟨hne, z0, hz1, hz2⟩
            have hGxa : G x a := ⟨hne, z0, hz1, hz2⟩
            have hfl : (insert a s).filter (G x) = insert a (s.filter (G x)) := by
              rw [Finset.filter_insert]; simp only [hGxa, ↓reduceIte]
            rw [hfl]
            have hcard_l : (insert a (s.filter (G x))).card = (s.filter (G x)).card + 1 :=
              Finset.card_insert_of_notMem (fun hm => ha (Finset.mem_filter.mp hm).1)
            rw [hcard_l]
            have hsplit : fsum (Finset.univ : Finset (Fin n))
                (fun z => ((insert a s).filter (fun y => x ≠ y ∧ A z x ∧ A z y)).card) =
                fsum (Finset.univ : Finset (Fin n))
                  (fun z => (if x ≠ a ∧ A z x ∧ A z a then 1 else 0) +
                    (s.filter (fun y => x ≠ y ∧ A z x ∧ A z y)).card) := by
              congr 1; ext z
              rw [Finset.filter_insert]
              by_cases hza : x ≠ a ∧ A z x ∧ A z a
              · split_ifs
                rw [Finset.card_insert_of_notMem (fun hm => ha (Finset.mem_filter.mp hm).1)]; omega
              · simp [hza]
            rw [hsplit, fsum_add]
            have hpos_z0 : 1 ≤ fsum (Finset.univ : Finset (Fin n))
                (fun z => if x ≠ a ∧ A z x ∧ A z a then 1 else 0) := by
              have hmem : z0 ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ z0
              have := fsum_insert (Finset.notMem_erase z0 Finset.univ)
                (fun z => if x ≠ a ∧ A z x ∧ A z a then 1 else 0)
              rw [Finset.insert_erase hmem] at this
              have hcond : x ≠ a ∧ A z0 x ∧ A z0 a := ⟨hne, hz1, hz2⟩
              rw [this]; simp [hcond]
            omega
          · rw [Finset.filter_insert]
            simp only [hGa, ↓reduceIte]
            exact Nat.le_trans ih (fsum_le_fsum _ (fun z _ =>
              Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert a s))))
      exact hstep Finset.univ
    have hswap : ∀ (S T : Finset (Fin n)) (g : Fin n → Fin n → ℕ),
        fsum S (fun x => fsum T (fun z => g x z)) = fsum T (fun z => fsum S (fun x => g x z)) := by
      intro S T g
      induction S using Finset.induction_on with
      | empty => simp [fsum_empty, fsum_const]
      | insert a s ha ih =>
        rw [fsum_insert ha, ih]
        have hstep : fsum T (fun z => fsum (insert a s) (fun x => g x z)) =
            fsum T (fun z => g a z + fsum s (fun x => g x z)) := by
          congr 1; ext z; exact fsum_insert ha (fun x => g x z)
        rw [hstep, fsum_add]
    have h2 : fsum (Finset.univ : Finset (Fin n)) (fun x => (Finset.univ.filter (G x)).card) ≤
        fsum (Finset.univ : Finset (Fin n)) (fun z =>
          fsum (Finset.univ : Finset (Fin n)) (fun x =>
            (Finset.univ.filter (fun y => x ≠ y ∧ A z x ∧ A z y)).card)) := by
      rw [← hswap]
      exact fsum_le_fsum _ (fun x _ => h1 x)
    have h3 : ∀ z : Fin n,
        fsum (Finset.univ : Finset (Fin n)) (fun x =>
          (Finset.univ.filter (fun y => x ≠ y ∧ A z x ∧ A z y)).card) = r * (r - 1) := by
      intro z
      have hsplit : fsum (Finset.univ : Finset (Fin n)) (fun x =>
            (Finset.univ.filter (fun y => x ≠ y ∧ A z x ∧ A z y)).card) =
          fsum (Finset.univ.filter (A z)) (fun x =>
            (Finset.univ.filter (fun y => x ≠ y ∧ A z x ∧ A z y)).card) +
          fsum (Finset.univ.filter (fun x => ¬ A z x)) (fun x =>
            (Finset.univ.filter (fun y => x ≠ y ∧ A z x ∧ A z y)).card) := by
        have hdisj : Disjoint (Finset.univ.filter (A z)) (Finset.univ.filter (fun x => ¬ A z x)) := by
          rw [Finset.disjoint_filter]; intro x _ h1 h2; exact h2 h1
        have hun : Finset.univ.filter (A z) ∪ Finset.univ.filter (fun x => ¬ A z x) = Finset.univ := by
          ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        rw [← fsum_union hdisj, hun]
      rw [hsplit]
      have hzero : fsum (Finset.univ.filter (fun x => ¬ A z x)) (fun x =>
          (Finset.univ.filter (fun y => x ≠ y ∧ A z x ∧ A z y)).card) = 0 := by
        have hle : fsum (Finset.univ.filter (fun x => ¬ A z x)) (fun x =>
            (Finset.univ.filter (fun y => x ≠ y ∧ A z x ∧ A z y)).card) ≤
            fsum (Finset.univ.filter (fun x => ¬ A z x)) (fun _ => 0) :=
          fsum_le_fsum _ (fun x hx => by
            have hnot := (Finset.mem_filter.mp hx).2
            have hemp : Finset.univ.filter (fun y => x ≠ y ∧ A z x ∧ A z y) = ∅ := by
              ext y; simp [hnot]
            rw [hemp]; exact Nat.le_refl 0)
        rw [fsum_const, Nat.mul_zero] at hle; omega
      have hpos : fsum (Finset.univ.filter (A z)) (fun x =>
          (Finset.univ.filter (fun y => x ≠ y ∧ A z x ∧ A z y)).card) = r * (r - 1) := by
        have heq : fsum (Finset.univ.filter (A z)) (fun x =>
            (Finset.univ.filter (fun y => x ≠ y ∧ A z x ∧ A z y)).card) =
            fsum (Finset.univ.filter (A z)) (fun _ => r - 1) := by
          have hle1 : fsum (Finset.univ.filter (A z)) (fun x =>
              (Finset.univ.filter (fun y => x ≠ y ∧ A z x ∧ A z y)).card) ≤
              fsum (Finset.univ.filter (A z)) (fun _ => r - 1) :=
            fsum_le_fsum _ (fun x hx => by
              have hAzx := (Finset.mem_filter.mp hx).2
              have hset : Finset.univ.filter (fun y => x ≠ y ∧ A z x ∧ A z y) =
                  (Finset.univ.filter (A z)).erase x := by
                ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hAzx]
                exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩
              rw [hset, Finset.card_erase_of_mem hx, hA_exact z])
          have hle2 : fsum (Finset.univ.filter (A z)) (fun _ => r - 1) ≤
              fsum (Finset.univ.filter (A z)) (fun x =>
                (Finset.univ.filter (fun y => x ≠ y ∧ A z x ∧ A z y)).card) :=
            fsum_le_fsum _ (fun x hx => by
              have hAzx := (Finset.mem_filter.mp hx).2
              have hset : Finset.univ.filter (fun y => x ≠ y ∧ A z x ∧ A z y) =
                  (Finset.univ.filter (A z)).erase x := by
                ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hAzx]
                exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩
              rw [hset, Finset.card_erase_of_mem hx, hA_exact z])
          omega
        rw [heq, fsum_const, hA_exact z]
      omega
    have h4 : fsum (Finset.univ : Finset (Fin n)) (fun z =>
          fsum (Finset.univ : Finset (Fin n)) (fun x =>
            (Finset.univ.filter (fun y => x ≠ y ∧ A z x ∧ A z y)).card)) ≤
        fsum (Finset.univ : Finset (Fin n)) (fun _ => r * (r - 1)) :=
      fsum_le_fsum _ (fun z _ => Nat.le_of_eq (h3 z))
    rw [fsum_const, Finset.card_univ, Fintype.card_fin] at h4
    exact Nat.le_trans h2 h4
  have hclaim2 : n ≤ k * (r * (r - 1) + 1) := by
    rw [Finset.card_univ, Fintype.card_fin] at hIbound
    have hstep : n * n ≤ n * (k * (r * (r - 1) + 1)) := by
      calc n * n = n ^ 2 := (Nat.pow_two n).symm
        _ ≤ I.card * (fsum Finset.univ (fun x => (Finset.univ.filter (G x)).card) + n) := hIbound
        _ ≤ k * (n * (r * (r - 1)) + n) :=
          Nat.mul_le_mul hIcard_le (Nat.add_le_add_right hEbound n)
        _ = n * (k * (r * (r - 1) + 1)) := by
          have : n * (r * (r - 1)) + n = n * (r * (r - 1) + 1) := by
            rw [Nat.mul_add, Nat.mul_one]
          rw [this, ← Nat.mul_assoc, Nat.mul_comm k n, Nat.mul_assoc]
    exact Nat.le_of_mul_le_mul_left hstep hn_pos
  exact ⟨n, hn_pos, A, Classical.decRel A, hA_exact, hA_loopless, hn_ge, hclaim2, hA_no⟩

-- ============================================================
-- Part 4: Fintype (Fin n → Fin q), Claims 3 & 4, strong induction
-- ============================================================

private def finFunEquiv (n q : ℕ) : (Fin (n + 1) → Fin q) ≃ (Fin n → Fin q) × Fin q where
  toFun f := (fun i => f ⟨i.val, by omega⟩, f ⟨n, by omega⟩)
  invFun p i := if h : i.val < n then p.1 ⟨i.val, h⟩ else p.2
  left_inv f := by
    funext i
    by_cases h : i.val < n
    · simp only [h, ↓reduceDIte]
    · simp only [h, ↓reduceDIte]
      have hi : i = ⟨n, by omega⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
      rw [hi]
  right_inv p := by
    apply Prod.ext
    · funext i
      simp only [i.isLt, ↓reduceDIte]
    · simp only [lt_irrefl, ↓reduceDIte]

private def finProdEquiv (a b : ℕ) : (Fin a × Fin b) ≃ Fin (a * b) where
  toFun p := ⟨p.1.val * b + p.2.val, by
    have h1 := p.1.isLt; have h2 := p.2.isLt
    calc p.1.val * b + p.2.val < p.1.val * b + b := Nat.add_lt_add_left h2 _
      _ = (p.1.val + 1) * b := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ a * b := Nat.mul_le_mul_right b h1⟩
  invFun k := (⟨k.val / b, Nat.div_lt_of_lt_mul (Nat.mul_comm a b ▸ k.isLt)⟩,
               ⟨k.val % b, Nat.mod_lt _ (by
                 by_contra hb; have hb0 : b = 0 := by omega
                 subst hb0; simp at k; exact Fin.elim0 k)⟩)
  left_inv p := by
    have hb : 0 < b := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 p.2)
    apply Prod.ext <;> apply Fin.ext
    · dsimp; rw [Nat.mul_comm p.1.val b, Nat.mul_add_div hb, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
    · dsimp; rw [Nat.mul_comm p.1.val b, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv k := by
    apply Fin.ext; dsimp
    rw [Nat.mul_comm, Nat.div_add_mod]

private def finFunEquivFin : (n q : ℕ) → (Fin n → Fin q) ≃ Fin (q ^ n)
  | 0, _ => {
      toFun := fun _ => ⟨0, by simp⟩
      invFun := fun _ => Fin.elim0
      left_inv := fun f => funext (fun i => Fin.elim0 i)
      right_inv := fun k => Fin.ext (by dsimp; have hk : k.val < 1 := k.isLt; omega)
    }
  | n + 1, q =>
    (finFunEquiv n q).trans
      ((Equiv.prodCongr (finFunEquivFin n q) (Equiv.refl (Fin q))).trans
        (finProdEquiv (q ^ n) q))

private lemma finsetEquivFin {α : Type} [DecidableEq α] (s : Finset α) :
    Nonempty (s ≃ Fin s.card) := by
  obtain ⟨f, hfinj, hfmem⟩ := finset_inj_fin s
  let g : Fin s.card → s := fun i => ⟨f i, hfmem i⟩
  have hginj : Function.Injective g := fun a b hab => hfinj (congrArg Subtype.val hab)
  have hgsurj : Function.Surjective g := by
    have himg : (Finset.univ : Finset (Fin s.card)).image f = s := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        exact hfmem i
      · rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
    intro ⟨x, hx⟩
    rw [← himg] at hx
    rcases Finset.mem_image.mp hx with ⟨i, _, hi⟩
    exact ⟨i, Subtype.ext hi⟩
  exact ⟨(Equiv.ofBijective g ⟨hginj, hgsurj⟩).symm⟩

private lemma card_finFun (n q : ℕ) :
    @Fintype.card (Fin n → Fin q) (Fintype.ofEquiv (Fin (q ^ n)) (finFunEquivFin n q).symm) = q ^ n := by
  let _ : Fintype (Fin n → Fin q) := Fintype.ofEquiv (Fin (q ^ n)) (finFunEquivFin n q).symm
  rw [Fintype.card_congr (finFunEquivFin n q), Fintype.card_fin]

private lemma card_fun_update_step {n q : ℕ} (S : Finset (Fin n)) (a : Fin n) (ha : a ∉ S)
    (P : Fin n → Fin q → Prop) [∀ x, DecidablePred (P x)] :
    let _ : Fintype (Fin n → Fin q) := Fintype.ofEquiv (Fin (q ^ n)) (finFunEquivFin n q).symm
    (Finset.univ.filter (fun χ : Fin n → Fin q => ∀ x ∈ insert a S, P x (χ x))).card * q =
      (Finset.univ.filter (P a)).card *
        (Finset.univ.filter (fun χ : Fin n → Fin q => ∀ x ∈ S, P x (χ x))).card := by
  let _ : Fintype (Fin n → Fin q) := Fintype.ofEquiv (Fin (q ^ n)) (finFunEquivFin n q).symm
  let L := Finset.univ.filter (fun χ : Fin n → Fin q => ∀ x ∈ insert a S, P x (χ x))
  let R := Finset.univ.filter (fun χ : Fin n → Fin q => ∀ x ∈ S, P x (χ x))
  let Pa := Finset.univ.filter (P a)
  change L.card * q = Pa.card * R.card
  obtain ⟨eL⟩ := finsetEquivFin L
  obtain ⟨ePa⟩ := finsetEquivFin Pa
  obtain ⟨eR⟩ := finsetEquivFin R
  let eMain : (L × Fin q) ≃ (Pa × R) := {
    toFun := fun p =>
      (⟨p.1.val a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp p.1.property).2 a (Finset.mem_insert_self a S)⟩⟩,
       ⟨Function.update p.1.val a p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => by
         have hne : x ≠ a := fun h => ha (h ▸ hx)
         rw [Function.update_of_ne hne]
         exact (Finset.mem_filter.mp p.1.property).2 x (Finset.mem_insert_of_mem hx)⟩⟩)
    invFun := fun p =>
      (⟨Function.update p.2.val a p.1.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · rw [Function.update_self]; exact (Finset.mem_filter.mp p.1.property).2
        · have hne : x ≠ a := fun h => ha (h ▸ hx')
          rw [Function.update_of_ne hne]
          exact (Finset.mem_filter.mp p.2.property).2 x hx'⟩⟩,
       p.2.val a)
    left_inv := fun p => by
      apply Prod.ext
      · apply Subtype.ext; funext x
        by_cases hx : x = a
        · subst hx; simp [Function.update_self]
        · simp [Function.update_of_ne hx]
      · simp [Function.update_self]
    right_inv := fun p => by
      apply Prod.ext
      · apply Subtype.ext; simp [Function.update_self]
      · apply Subtype.ext; funext x
        by_cases hx : x = a
        · subst hx; simp [Function.update_self]
        · simp [Function.update_of_ne hx]
  }
  let eFin : Fin (L.card * q) ≃ Fin (Pa.card * R.card) :=
    (finProdEquiv L.card q).symm.trans
      ((Equiv.prodCongr eL.symm (Equiv.refl (Fin q))).trans
        (eMain.trans
          ((Equiv.prodCongr ePa eR).trans
            (finProdEquiv Pa.card R.card))))
  have h := Fintype.card_congr eFin
  simpa only [Fintype.card_fin] using h

private lemma card_fun_const {n q c : ℕ} (hq : 0 < q) (S : Finset (Fin n))
    (P : Fin n → Fin q → Prop) [∀ x, DecidablePred (P x)]
    (hc : ∀ x ∈ S, (Finset.univ.filter (P x)).card = c) :
    let : Fintype (Fin n → Fin q) := Fintype.ofEquiv (Fin (q ^ n)) (finFunEquivFin n q).symm
    (Finset.univ.filter (fun χ : Fin n → Fin q => ∀ x ∈ S, P x (χ x))).card =
      c ^ S.card * q ^ (n - S.card) := by
  let : Fintype (Fin n → Fin q) := Fintype.ofEquiv (Fin (q ^ n)) (finFunEquivFin n q).symm
  have hmul : ∀ T : Finset (Fin n),
      (∀ x ∈ T, (Finset.univ.filter (P x)).card = c) →
      (Finset.univ.filter (fun χ : Fin n → Fin q => ∀ x ∈ T, P x (χ x))).card * q ^ T.card =
        c ^ T.card * q ^ n := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.filter_true,
        Finset.card_univ, Finset.card_empty, Nat.pow_zero, Nat.mul_one, Nat.one_mul]
      exact card_finFun n q
    | @insert a T ha ih =>
      intro hT
      rw [Finset.card_insert_of_notMem ha, Nat.pow_succ, Nat.pow_succ]
      have hstep := card_fun_update_step T a ha P
      rw [hT a (Finset.mem_insert_self a T)] at hstep
      have hih := ih (fun x hx => hT x (Finset.mem_insert_of_mem hx))
      calc (Finset.univ.filter (fun χ : Fin n → Fin q => ∀ x ∈ insert a T, P x (χ x))).card * (q ^ T.card * q)
          = ((Finset.univ.filter (fun χ : Fin n → Fin q => ∀ x ∈ insert a T, P x (χ x))).card * q) * q ^ T.card := by
            rw [Nat.mul_assoc, Nat.mul_comm (q ^ T.card) q, ← Nat.mul_assoc]
        _ = (c * (Finset.univ.filter (fun χ : Fin n → Fin q => ∀ x ∈ T, P x (χ x))).card) * q ^ T.card := by
            rw [hstep]
        _ = c * ((Finset.univ.filter (fun χ : Fin n → Fin q => ∀ x ∈ T, P x (χ x))).card * q ^ T.card) := by
            rw [Nat.mul_assoc]
        _ = c * (c ^ T.card * q ^ n) := by rw [hih]
        _ = (c ^ T.card * c) * q ^ n := by
            rw [← Nat.mul_assoc, Nat.mul_comm c (c ^ T.card)]
  have hS := hmul S hc
  have hSle : S.card ≤ n := by
    have := Finset.card_le_univ S
    simpa [Fintype.card_fin] using this
  have hqpow : q ^ n = q ^ (n - S.card) * q ^ S.card := by
    rw [← Nat.pow_add, Nat.sub_add_cancel hSle]
  rw [hqpow, ← Nat.mul_assoc] at hS
  exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hq) hS

private lemma card_filter_exists_le {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (s : Finset β) (P : β → α → Prop) [∀ b, DecidablePred (P b)]
    [DecidablePred (fun x => ∃ b ∈ s, P b x)] :
    (Finset.univ.filter (fun x : α => ∃ b ∈ s, P b x)).card ≤
      fsum s (fun b => (Finset.univ.filter (P b)).card) := by
  have hmain : ∀ t : Finset β,
      (@Finset.filter α (fun x => ∃ b ∈ t, P b x) (fun x => Finset.decidableExistsAndFinset) Finset.univ).card ≤
        fsum t (fun b => (Finset.univ.filter (P b)).card) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp [fsum_empty]
    | @insert b t hb ih =>
      rw [fsum_insert hb]
      have hsub : (@Finset.filter α (fun x => ∃ b' ∈ insert b t, P b' x) (fun x => Finset.decidableExistsAndFinset) Finset.univ) ⊆
          Finset.univ.filter (P b) ∪
          (@Finset.filter α (fun x => ∃ b' ∈ t, P b' x) (fun x => Finset.decidableExistsAndFinset) Finset.univ) := by
        intro x hx
        rw [Finset.mem_filter] at hx
        rcases hx.2 with ⟨b', hb', hP⟩
        rw [Finset.mem_union]
        rcases Finset.mem_insert.mp hb' with rfl | hbt
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, b', hbt, hP⟩)
      calc (@Finset.filter α (fun x => ∃ b' ∈ insert b t, P b' x) (fun x => Finset.decidableExistsAndFinset) Finset.univ).card
          ≤ (Finset.univ.filter (P b) ∪
              (@Finset.filter α (fun x => ∃ b' ∈ t, P b' x) (fun x => Finset.decidableExistsAndFinset) Finset.univ)).card :=
            Finset.card_le_card hsub
        _ ≤ (Finset.univ.filter (P b)).card +
              (@Finset.filter α (fun x => ∃ b' ∈ t, P b' x) (fun x => Finset.decidableExistsAndFinset) Finset.univ).card :=
            Finset.card_union_le _ _
        _ ≤ (Finset.univ.filter (P b)).card + fsum t (fun b' => (Finset.univ.filter (P b')).card) :=
            Nat.add_le_add_left ih _
  calc (Finset.univ.filter (fun x : α => ∃ b ∈ s, P b x)).card
      = (@Finset.filter α (fun x => ∃ b ∈ s, P b x) (fun x => Finset.decidableExistsAndFinset) Finset.univ).card := by
        congr 1; ext x; simp
    _ ≤ fsum s (fun b => (Finset.univ.filter (P b)).card) := hmain s

private lemma two_mul_succ_pow_ge_five {k : ℕ} (hk : 1 ≤ k) :
    5 * k ^ (k + 1) ≤ 2 * (k + 1) ^ (k + 1) := by
  have hbinom : ∀ m : ℕ, 2 ≤ m →
      2 * k ^ m + 2 * m * k ^ (m - 1) + m * (m - 1) * k ^ (m - 2) ≤ 2 * (k + 1) ^ m := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm2 : m = 1
      · subst hm2
        simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.pow_zero, Nat.pow_one, Nat.mul_one]
        have : (k + 1) ^ 2 = k * k + 2 * k + 1 := by
          rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        rw [this, Nat.pow_two]; omega
      · have hm_ge : 2 ≤ m := by omega
        have hih := ih hm_ge
        rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one]
        have h1 : (2 * k ^ m + 2 * m * k ^ (m - 1) + m * (m - 1) * k ^ (m - 2)) * (k + 1) ≤
            2 * (k + 1) ^ m * (k + 1) := Nat.mul_le_mul_right (k + 1) hih
        have hpow1 : k ^ m = k ^ (m - 1) * k := by
          have : m = (m - 1) + 1 := by omega
          conv_lhs => rw [this, Nat.pow_succ]
        have hpow2 : k ^ (m - 1) = k ^ (m - 2) * k := by
          have : m - 1 = (m - 2) + 1 := by omega
          conv_lhs => rw [this, Nat.pow_succ]
        have hpow3 : k ^ (m + 1) = k ^ m * k := Nat.pow_succ k m
        have hsub1 : m + 1 - 1 = m := by omega
        have hsub2 : m + 1 - 2 = m - 1 := by omega
        rw [hsub1, hsub2]
        have hexp : 2 * k ^ (m + 1) + 2 * (m + 1) * k ^ m + (m + 1) * m * k ^ (m - 1) ≤
            (2 * k ^ m + 2 * m * k ^ (m - 1) + m * (m - 1) * k ^ (m - 2)) * (k + 1) := by
          have ha : (2 * k ^ m + 2 * m * k ^ (m - 1) + m * (m - 1) * k ^ (m - 2)) * (k + 1) =
              2 * k ^ (m + 1) + 2 * k ^ m + 2 * m * k ^ m + 2 * m * k ^ (m - 1) +
                m * (m - 1) * k ^ (m - 1) + m * (m - 1) * k ^ (m - 2) := by
            rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.add_mul,
              Nat.mul_assoc 2 (k ^ m) k, ← hpow3,
              Nat.mul_assoc (2 * m) (k ^ (m - 1)) k, ← hpow1,
              Nat.mul_assoc (m * (m - 1)) (k ^ (m - 2)) k, ← hpow2]
            omega
          rw [ha]
          have h2m : 2 * (m + 1) * k ^ m = 2 * k ^ m + 2 * m * k ^ m := by
            rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]; omega
          have hm1 : (m + 1) * m * k ^ (m - 1) = 2 * m * k ^ (m - 1) + m * (m - 1) * k ^ (m - 1) := by
            have : (m + 1) * m = 2 * m + m * (m - 1) := by
              have hms : m = (m - 1) + 1 := by omega
              have hsq : m * m = m * (m - 1) + m := by
                calc m * m = m * ((m - 1) + 1) := by rw [← hms]
                  _ = m * (m - 1) + m := by rw [Nat.mul_add, Nat.mul_one]
              rw [Nat.add_mul, Nat.one_mul, hsq]; omega
            rw [this, Nat.add_mul]
          rw [h2m, hm1]; omega
        have hmul2 : 2 * (k + 1) ^ (m + 1) = 2 * (k + 1) ^ m * (k + 1) := by
          rw [Nat.pow_succ, Nat.mul_assoc]
        rw [hmul2]
        exact le_trans hexp h1
  have h := hbinom (k + 1) (by omega)
  have hsub1 : k + 1 - 1 = k := by omega
  have hsub2 : k + 1 - 2 = k - 1 := by omega
  rw [hsub1, hsub2] at h
  have hpow1 : k ^ (k + 1) = k ^ k * k := Nat.pow_succ k k
  have hpow2 : k ^ k = k ^ (k - 1) * k := by
    have hks : k = (k - 1) + 1 := by omega
    calc k ^ k = k ^ ((k - 1) + 1) := by rw [← hks]
      _ = k ^ (k - 1) * k := Nat.pow_succ k (k - 1)
  have h5 : 5 * k ^ (k + 1) ≤ 2 * k ^ (k + 1) + 2 * (k + 1) * k ^ k + (k + 1) * k * k ^ (k - 1) := by
    have h1 : 2 * (k + 1) * k ^ k = 2 * k ^ (k + 1) + 2 * k ^ k := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm k (k ^ k), ← hpow1]
    have h2 : (k + 1) * k * k ^ (k - 1) = k ^ (k + 1) + k ^ k := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_assoc,
        Nat.mul_comm k (k ^ (k - 1)), ← hpow2, Nat.mul_comm k (k ^ k), ← hpow1]
    rw [h1, h2]; omega
  exact le_trans h5 h

private lemma claim3_arith {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 511) :
    let r := 32 * (k + 1)
    (k * (r * (r - 1) + 1) + (k + 1)) * k ^ r < (k + 1) ^ r := by
  intro r
  have h52 := two_mul_succ_pow_ge_five hk1
  have hpow32 : (5 * k ^ (k + 1)) ^ 32 ≤ (2 * (k + 1) ^ (k + 1)) ^ 32 :=
    Nat.pow_le_pow_left h52 32
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpow32
  have hr_eq : (k + 1) * 32 = r := Nat.mul_comm (k + 1) 32
  rw [hr_eq] at hpow32
  have hcoef : (k * (r * (r - 1) + 1) + (k + 1)) * 2 ^ 32 < 5 ^ 32 := by
    have hr_le : r ≤ 32 * 512 := by omega
    have hr2 : r * (r - 1) + 1 ≤ (32 * 512) * (32 * 512) := by
      have : r * (r - 1) ≤ (32 * 512) * (32 * 512 - 1) :=
        Nat.mul_le_mul hr_le (by omega)
      omega
    have hkr : k * (r * (r - 1) + 1) + (k + 1) ≤ 511 * ((32 * 512) * (32 * 512)) + 512 := by
      have := Nat.mul_le_mul hk2 hr2
      omega
    have hnum : (511 * ((32 * 512) * (32 * 512)) + 512) * 2 ^ 32 < 5 ^ 32 := by decide
    exact lt_of_le_of_lt (Nat.mul_le_mul_right (2 ^ 32) hkr) hnum
  have hpos : 0 < k ^ r := Nat.pow_pos (by omega)
  have hstrict : (k * (r * (r - 1) + 1) + (k + 1)) * k ^ r * 2 ^ 32 < 2 ^ 32 * (k + 1) ^ r := by
    calc (k * (r * (r - 1) + 1) + (k + 1)) * k ^ r * 2 ^ 32
        = ((k * (r * (r - 1) + 1) + (k + 1)) * 2 ^ 32) * k ^ r := by
          rw [Nat.mul_assoc, Nat.mul_comm (k ^ r) (2 ^ 32), ← Nat.mul_assoc]
      _ < 5 ^ 32 * k ^ r := Nat.mul_lt_mul_of_pos_right hcoef hpos
      _ ≤ 2 ^ 32 * (k + 1) ^ r := hpow32
  rw [Nat.mul_comm (2 ^ 32) ((k + 1) ^ r)] at hstrict
  exact Nat.lt_of_mul_lt_mul_right hstrict

private lemma no_ce_small {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 511)
    (hih : ∀ m, 0 < m → ∀ (B : Fin m → Fin m → Prop) [DecidableRel B],
      (∀ v, 32 * (k + 1) - 1 ≤ (Finset.univ.filter (B v)).card) → PacksVDisj B k) :
    ¬HasCE k (32 * (k + 1)) := by
  intro hce
  let r := 32 * (k + 1)
  have hr2 : 2 ≤ r := by omega
  obtain ⟨n, _hn, A, hdec, hA_exact, hA_loopless, hn_ge, hn_le, hA_no⟩ :=
    min_ce_props k r hk1 hr2 hih hce
  let : DecidableRel A := hdec
  let : Fintype (Fin n → Fin (k + 1)) := Fintype.ofEquiv (Fin ((k + 1) ^ n)) (finFunEquivFin n (k + 1)).symm
  let BadV : Fin n → (Fin n → Fin (k + 1)) → Prop := fun v χ => ∀ w, A v w → χ w ≠ χ v
  let BadC : Fin (k + 1) → (Fin n → Fin (k + 1)) → Prop := fun c χ => ∀ v, χ v ≠ c
  have hBadV_card : ∀ v : Fin n,
      (Finset.univ.filter (BadV v)).card ≤ k ^ r * (k + 1) ^ (n - r) := by
    intro v
    let Nv := Finset.univ.filter (A v)
    have hNv_card : Nv.card = r := hA_exact v
    have hv_not_mem : v ∉ Nv := by
      simp only [Nv, Finset.mem_filter, Finset.mem_univ, true_and]; exact hA_loopless v
    have hsub : Finset.univ.filter (BadV v) ⊆
        Finset.univ.filter (fun χ : Fin n → Fin (k + 1) =>
          ∃ c ∈ (Finset.univ : Finset (Fin (k + 1))),
            ∀ x ∈ insert v Nv, if x = v then χ x = c else χ x ≠ c) := by
      intro χ hχ
      rw [Finset.mem_filter] at hχ ⊢
      refine ⟨Finset.mem_univ _, χ v, Finset.mem_univ _, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · simp
      · have hne : x ≠ v := fun h => hv_not_mem (h ▸ hx')
        simp only [hne, ↓reduceIte]
        exact hχ.2 x (Finset.mem_filter.mp hx').2
    have hle1 := le_trans (Finset.card_le_card hsub)
      (card_filter_exists_le (Finset.univ : Finset (Fin (k + 1)))
        (fun c (χ : Fin n → Fin (k + 1)) => ∀ x ∈ insert v Nv, if x = v then χ x = c else χ x ≠ c))
    have hterm : ∀ c : Fin (k + 1),
        (Finset.univ.filter (fun χ : Fin n → Fin (k + 1) =>
          ∀ x ∈ insert v Nv, if x = v then χ x = c else χ x ≠ c)).card * (k + 1) =
        k ^ r * (k + 1) ^ (n - r) := by
      intro c
      let P : Fin n → Fin (k + 1) → Prop := fun x y => if x = v then y = c else y ≠ c
      have hstep := card_fun_update_step Nv v hv_not_mem P
      have hPv : (Finset.univ.filter (P v)).card = 1 := by
        have : Finset.univ.filter (P v) = ({c} : Finset (Fin (k + 1))) := by
          ext y; simp [P]
        rw [this, Finset.card_singleton]
      have hPNv : ∀ x ∈ Nv, (Finset.univ.filter (P x)).card = k := by
        intro x hx
        have hne : x ≠ v := fun h => hv_not_mem (h ▸ hx)
        have : Finset.univ.filter (P x) = Finset.univ.erase c := by
          ext y; simp [P, hne]
        rw [this, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin]
        omega
      have hNv_cnt := card_fun_const (by omega : 0 < k + 1) Nv P hPNv
      rw [hNv_card] at hNv_cnt
      rw [hstep, hPv, Nat.one_mul, hNv_cnt]
    have hsum_mul : fsum (Finset.univ : Finset (Fin (k + 1)))
        (fun c => (Finset.univ.filter (fun χ : Fin n → Fin (k + 1) =>
          ∀ x ∈ insert v Nv, if x = v then χ x = c else χ x ≠ c)).card) * (k + 1) =
        (k + 1) * (k ^ r * (k + 1) ^ (n - r)) := by
      rw [Nat.mul_comm, ← fsum_mul_left]
      have heq : fsum (Finset.univ : Finset (Fin (k + 1)))
          (fun c => (k + 1) * (Finset.univ.filter (fun χ : Fin n → Fin (k + 1) =>
            ∀ x ∈ insert v Nv, if x = v then χ x = c else χ x ≠ c)).card) =
          fsum (Finset.univ : Finset (Fin (k + 1))) (fun _ => k ^ r * (k + 1) ^ (n - r)) := by
        congr 1; ext c; rw [Nat.mul_comm]; exact hterm c
      rw [heq, fsum_const, Finset.card_univ, Fintype.card_fin]
    have hsum_eq : fsum (Finset.univ : Finset (Fin (k + 1)))
        (fun c => (Finset.univ.filter (fun χ : Fin n → Fin (k + 1) =>
          ∀ x ∈ insert v Nv, if x = v then χ x = c else χ x ≠ c)).card) =
        k ^ r * (k + 1) ^ (n - r) := by
      rw [Nat.mul_comm (k + 1)] at hsum_mul
      exact Nat.eq_of_mul_eq_mul_right (by omega) hsum_mul
    rw [hsum_eq] at hle1
    exact hle1
  have hBadC_card : ∀ c : Fin (k + 1),
      (Finset.univ.filter (BadC c)).card ≤ k ^ r * (k + 1) ^ (n - r) := by
    intro c
    let P : Fin n → Fin (k + 1) → Prop := fun _ y => y ≠ c
    have hPc : ∀ x ∈ (Finset.univ : Finset (Fin n)), (Finset.univ.filter (P x)).card = k := by
      intro x _
      have : Finset.univ.filter (P x) = Finset.univ.erase c := by ext y; simp [P]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin]
      omega
    have hcnt := card_fun_const (by omega : 0 < k + 1) (Finset.univ : Finset (Fin n)) P hPc
    simp only [Finset.card_univ, Fintype.card_fin, Nat.sub_self, Nat.pow_zero, Nat.mul_one] at hcnt
    have heq : Finset.univ.filter (BadC c) =
        Finset.univ.filter (fun χ : Fin n → Fin (k + 1) => ∀ x ∈ (Finset.univ : Finset (Fin n)), P x (χ x)) := by
      ext χ; simp [BadC, P]
    rw [heq, hcnt]
    have hkn : k ^ n = k ^ r * k ^ (n - r) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (by omega : r ≤ n)]
    rw [hkn]
    exact Nat.mul_le_mul_left (k ^ r) (Nat.pow_le_pow_left (by omega) (n - r))
  let AllBad := Finset.univ.filter (fun χ : Fin n → Fin (k + 1) =>
    (∃ v ∈ (Finset.univ : Finset (Fin n)), BadV v χ) ∨
    (∃ c ∈ (Finset.univ : Finset (Fin (k + 1))), BadC c χ))
  have hAllBad_lt : AllBad.card < (k + 1) ^ n := by
    have hsub : AllBad ⊆
        Finset.univ.filter (fun χ => ∃ v ∈ (Finset.univ : Finset (Fin n)), BadV v χ) ∪
        Finset.univ.filter (fun χ => ∃ c ∈ (Finset.univ : Finset (Fin (k + 1))), BadC c χ) := by
      intro χ hχ
      rw [Finset.mem_filter] at hχ
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hχ.2 with h1 | h2
      · exact Or.inl ⟨Finset.mem_univ _, h1⟩
      · exact Or.inr ⟨Finset.mem_univ _, h2⟩
    have h1 := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have h2 := card_filter_exists_le (Finset.univ : Finset (Fin n)) BadV
    have h3 := card_filter_exists_le (Finset.univ : Finset (Fin (k + 1))) BadC
    have h2' : fsum (Finset.univ : Finset (Fin n)) (fun v => (Finset.univ.filter (BadV v)).card) ≤
        n * (k ^ r * (k + 1) ^ (n - r)) := by
      calc fsum (Finset.univ : Finset (Fin n)) (fun v => (Finset.univ.filter (BadV v)).card)
          ≤ fsum (Finset.univ : Finset (Fin n)) (fun _ => k ^ r * (k + 1) ^ (n - r)) :=
            fsum_le_fsum _ (fun v _ => hBadV_card v)
        _ = n * (k ^ r * (k + 1) ^ (n - r)) := by rw [fsum_const, Finset.card_univ, Fintype.card_fin]
    have h3' : fsum (Finset.univ : Finset (Fin (k + 1))) (fun c => (Finset.univ.filter (BadC c)).card) ≤
        (k + 1) * (k ^ r * (k + 1) ^ (n - r)) := by
      calc fsum (Finset.univ : Finset (Fin (k + 1))) (fun c => (Finset.univ.filter (BadC c)).card)
          ≤ fsum (Finset.univ : Finset (Fin (k + 1))) (fun _ => k ^ r * (k + 1) ^ (n - r)) :=
            fsum_le_fsum _ (fun c _ => hBadC_card c)
        _ = (k + 1) * (k ^ r * (k + 1) ^ (n - r)) := by rw [fsum_const, Finset.card_univ, Fintype.card_fin]
    have htot : AllBad.card ≤ (n + (k + 1)) * (k ^ r * (k + 1) ^ (n - r)) := by
      rw [Nat.add_mul]; omega
    have harith := claim3_arith hk1 hk2
    have hnk : n + (k + 1) ≤ k * (r * (r - 1) + 1) + (k + 1) := by omega
    have hlt1 : (n + (k + 1)) * k ^ r < (k + 1) ^ r :=
      lt_of_le_of_lt (Nat.mul_le_mul_right (k ^ r) hnk) harith
    have hpow : (k + 1) ^ n = (k + 1) ^ r * (k + 1) ^ (n - r) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (by omega : r ≤ n)]
    rw [hpow]
    calc AllBad.card
        ≤ ((n + (k + 1)) * k ^ r) * (k + 1) ^ (n - r) := by rw [Nat.mul_assoc]; exact htot
      _ < (k + 1) ^ r * (k + 1) ^ (n - r) :=
          Nat.mul_lt_mul_of_pos_right hlt1 (Nat.pow_pos (by omega))
  have hgood : ∃ χ : Fin n → Fin (k + 1), χ ∉ AllBad := by
    by_contra hnone
    have hall : AllBad = Finset.univ := by
      ext χ; simp only [Finset.mem_univ, iff_true]
      by_contra hnot; exact hnone ⟨χ, hnot⟩
    rw [hall, Finset.card_univ, card_finFun] at hAllBad_lt
    omega
  obtain ⟨χ, hχ⟩ := hgood
  have hχV : ∀ v : Fin n, ∃ w, A v w ∧ χ w = χ v := by
    intro v
    by_contra hno
    apply hχ
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Or.inl ⟨v, Finset.mem_univ _, fun w hvw heq => hno ⟨w, hvw, heq⟩⟩⟩
  have hχC : ∀ c : Fin (k + 1), ∃ v : Fin n, χ v = c := by
    intro c
    by_contra hno
    apply hχ
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, Or.inr ⟨c, Finset.mem_univ _, fun v hv => hno ⟨v, hv⟩⟩⟩
  have hcyc : ∀ c : Fin (k + 1), ∃ L, 0 < L ∧ ∃ f : Fin L → Fin n,
      Function.Injective f ∧ (∀ j, A (f j) (f (finRotate L j))) ∧ (∀ j, χ (f j) = c) := by
    intro c
    obtain ⟨v0, hv0⟩ := hχC c
    have : Nonempty {v : Fin n // χ v = c} := ⟨⟨v0, hv0⟩⟩
    have h1 := has_one_cycle (fun x y : {v : Fin n // χ v = c} => A x.val y.val) (fun x => by
      obtain ⟨w, hxw, hwc⟩ := hχV x.val
      exact Finset.card_pos.mpr ⟨⟨w, hwc.trans x.property⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxw⟩⟩)
    rcases h1 with ⟨m1, c1, hc1, _⟩
    obtain ⟨hL, hginj, hgadj⟩ := hc1 0
    exact ⟨m1 0, hL, fun j => (c1 0 j).val, fun a b hab => hginj (Subtype.ext hab), hgadj, fun j => (c1 0 j).property⟩
  choose Ls hLs fs hfs_inj hfs_adj hfs_col using hcyc
  apply hA_no
  refine ⟨Ls, fs, fun i => ⟨hLs i, hfs_inj i, hfs_adj i⟩, fun i j hij => ?_⟩
  rw [Set.disjoint_left]
  rintro x ⟨a, rfl⟩ ⟨b, hab⟩
  have h1 := hfs_col i a
  have h2 := hfs_col j b
  rw [hab] at h2
  exact hij (h1.symm.trans h2)

-- Direct tilted 2-coloring sum over Fin n → Fin 2 (no Finset.powerset needed!)
private lemma fsum_univ_invol {α : Type} [Fintype α] [DecidableEq α]
    (τ : α → α) (hτ : ∀ x, τ (τ x) = x) (g : α → ℕ) :
    fsum (Finset.univ : Finset α) (fun x => g (τ x)) = fsum (Finset.univ : Finset α) g := by
  have hτ_inj : Function.Injective τ := fun a b hab => by
    have := congrArg τ hab; rw [hτ, hτ] at this; exact this
  have haux : ∀ s : Finset α, fsum (s.image τ) g = fsum s (fun x => g (τ x)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [fsum_empty]
    | @insert a s ha ih =>
      have hnot : τ a ∉ s.image τ := by
        rw [Finset.mem_image]; rintro ⟨b, hbs, hba⟩; exact ha (hτ_inj hba ▸ hbs)
      rw [Finset.image_insert, fsum_insert hnot, fsum_insert ha, ih]
  have himg : (Finset.univ : Finset α).image τ = Finset.univ := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨τ x, hτ x⟩
  rw [← haux Finset.univ, himg]

private lemma tilted_2col_sum {n : ℕ} (v : Fin n) (S : Finset (Fin n)) (hv : v ∉ S) (a b : ℕ) :
    let : Fintype (Fin n → Fin 2) := Fintype.ofEquiv (Fin (2 ^ n)) (finFunEquivFin n 2).symm
    fsum (Finset.univ : Finset (Fin n → Fin 2))
      (fun χ => a ^ (S.filter (fun w => χ w = χ v)).card *
        b ^ (S.card - (S.filter (fun w => χ w = χ v)).card)) * 2 ^ S.card =
      (a + b) ^ S.card * 2 ^ n := by
  let : Fintype (Fin n → Fin 2) := Fintype.ofEquiv (Fin (2 ^ n)) (finFunEquivFin n 2).symm
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.filter_empty, Finset.card_empty, Nat.sub_self, Nat.pow_zero, Nat.mul_one,
      Nat.one_mul, fsum_const, Finset.card_univ]
    exact card_finFun n 2
  | @insert x S hx ih =>
    have hxv : x ≠ v := fun h => hv (h ▸ Finset.mem_insert_self x S)
    have hvS : v ∉ S := fun h => hv (Finset.mem_insert_of_mem h)
    have hih := ih hvS
    let flip : (Fin n → Fin 2) → (Fin n → Fin 2) := fun χ =>
      Function.update χ x (if χ x = 0 then 1 else 0)
    have hflip_invol : ∀ χ, flip (flip χ) = χ := by
      intro χ; funext y
      by_cases hy : y = x
      · subst hy; dsimp only [flip]; simp only [Function.update_self]
        by_cases h1 : χ y = 0
        · simp [h1]
        · have h2 : χ y = 1 := Fin.ext (by
            have hlt := (χ y).isLt
            have h0 : (χ y).val ≠ 0 := fun h => h1 (Fin.ext h)
            omega)
          simp [h2]
      · dsimp only [flip]; simp [Function.update_of_ne hy]
    let W : (Fin n → Fin 2) → ℕ := fun χ =>
      a ^ ((insert x S).filter (fun w => χ w = χ v)).card *
      b ^ ((insert x S).card - ((insert x S).filter (fun w => χ w = χ v)).card)
    let W0 : (Fin n → Fin 2) → ℕ := fun χ =>
      a ^ (S.filter (fun w => χ w = χ v)).card *
      b ^ (S.card - (S.filter (fun w => χ w = χ v)).card)
    have hpair : ∀ χ, W χ + W (flip χ) = (a + b) * W0 χ := by
      intro χ
      have hfv : flip χ v = χ v := Function.update_of_ne hxv.symm _ _
      have hfx : flip χ x ≠ χ x := by
        dsimp only [flip]; rw [Function.update_self]
        split_ifs with h
        · rw [h]; decide
        · exact fun h' => h h'.symm
      have hfS : S.filter (fun w => flip χ w = flip χ v) = S.filter (fun w => χ w = χ v) := by
        ext w; simp only [Finset.mem_filter, hfv]
        constructor
        · rintro ⟨hwS, hw⟩
          have hwx : w ≠ x := fun h => hx (h ▸ hwS)
          dsimp only [flip] at hw; rw [Function.update_of_ne hwx] at hw; exact ⟨hwS, hw⟩
        · rintro ⟨hwS, hw⟩
          have hwx : w ≠ x := fun h => hx (h ▸ hwS)
          dsimp only [flip]; rw [Function.update_of_ne hwx]; exact ⟨hwS, hw⟩
      have hcard_ins : (insert x S).card = S.card + 1 := Finset.card_insert_of_notMem hx
      have hleS : (S.filter (fun w => χ w = χ v)).card ≤ S.card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have hnotS : x ∉ S.filter (fun w => χ w = χ v) := fun hm => hx (Finset.mem_filter.mp hm).1
      have hnotSf : x ∉ S.filter (fun w => flip χ w = flip χ v) := by rw [hfS]; exact hnotS
      have hsub1 : S.card + 1 - ((S.filter (fun w => χ w = χ v)).card + 1) =
          S.card - (S.filter (fun w => χ w = χ v)).card := by omega
      have hsub2 : S.card + 1 - (S.filter (fun w => χ w = χ v)).card =
          (S.card - (S.filter (fun w => χ w = χ v)).card) + 1 := by omega
      by_cases hxeq : χ x = χ v
      · have hfxne : flip χ x ≠ flip χ v := by rw [hfv, ← hxeq]; exact hfx
        have hW1 : W χ = a * W0 χ := by
          dsimp only [W, W0]
          rw [Finset.filter_insert, hcard_ins]
          simp only [hxeq, ↓reduceIte, Finset.card_insert_of_notMem hnotS, hsub1, Nat.pow_succ]
          rw [Nat.mul_comm (a ^ _) a, Nat.mul_assoc]
        have hW2 : W (flip χ) = b * W0 χ := by
          dsimp only [W, W0]
          rw [Finset.filter_insert, hcard_ins]
          simp only [hfxne, ↓reduceIte, hfS, hsub2, Nat.pow_succ]
          rw [Nat.mul_comm (b ^ _) b, ← Nat.mul_assoc, Nat.mul_comm (a ^ _) b, Nat.mul_assoc]
        rw [hW1, hW2, Nat.add_mul]
      · have hfxeq : flip χ x = flip χ v := by
          rw [hfv]; dsimp only [flip]; rw [Function.update_self]
          have hxlt := (χ x).isLt
          have hvlt := (χ v).isLt
          split_ifs with h0
          · apply Fin.ext
            have : (χ v).val ≠ 0 := fun h => hxeq (h0.trans (Fin.ext h).symm)
            omega
          · apply Fin.ext
            have hx1 : (χ x).val = 1 := by
              have : (χ x).val ≠ 0 := fun h => h0 (Fin.ext h)
              omega
            have : (χ v).val ≠ 1 := fun h => hxeq (Fin.ext (by omega))
            omega
        have hW1 : W χ = b * W0 χ := by
          dsimp only [W, W0]
          rw [Finset.filter_insert, hcard_ins]
          simp only [hxeq, ↓reduceIte, hsub2, Nat.pow_succ]
          rw [Nat.mul_comm (b ^ _) b, ← Nat.mul_assoc, Nat.mul_comm (a ^ _) b, Nat.mul_assoc]
        have hW2 : W (flip χ) = a * W0 χ := by
          dsimp only [W, W0]
          rw [Finset.filter_insert, hcard_ins]
          simp only [hfxeq, ↓reduceIte, hfS, Finset.card_insert_of_notMem hnotS, hsub1, Nat.pow_succ]
          rw [Nat.mul_comm (a ^ _) a, Nat.mul_assoc]
        rw [hW1, hW2, Nat.add_comm (b * W0 χ), Nat.add_mul]
    have hsum2 : fsum (Finset.univ : Finset (Fin n → Fin 2)) W * 2 =
        (a + b) * fsum (Finset.univ : Finset (Fin n → Fin 2)) W0 := by
      have h1 : fsum (Finset.univ : Finset (Fin n → Fin 2)) W * 2 =
          fsum (Finset.univ : Finset (Fin n → Fin 2)) W +
          fsum (Finset.univ : Finset (Fin n → Fin 2)) (fun χ => W (flip χ)) := by
        rw [fsum_univ_invol flip hflip_invol W]; omega
      rw [h1, ← fsum_add, ← fsum_mul_left]
      congr 1; ext χ; exact hpair χ
    change fsum (Finset.univ : Finset (Fin n → Fin 2)) W * 2 ^ (insert x S).card = (a + b) ^ (insert x S).card * 2 ^ n
    rw [Finset.card_insert_of_notMem hx, Nat.pow_succ, Nat.pow_succ]
    calc fsum (Finset.univ : Finset (Fin n → Fin 2)) W * (2 ^ S.card * 2)
        = (fsum (Finset.univ : Finset (Fin n → Fin 2)) W * 2) * 2 ^ S.card := by
          rw [Nat.mul_assoc, Nat.mul_comm (2 ^ S.card) 2, ← Nat.mul_assoc]
      _ = ((a + b) * fsum (Finset.univ : Finset (Fin n → Fin 2)) W0) * 2 ^ S.card := by rw [hsum2]
      _ = (a + b) * (fsum (Finset.univ : Finset (Fin n → Fin 2)) W0 * 2 ^ S.card) := Nat.mul_assoc _ _ _
      _ = (a + b) * ((a + b) ^ S.card * 2 ^ n) := by rw [hih]
      _ = (a + b) ^ S.card * (a + b) * 2 ^ n := by
          rw [← Nat.mul_assoc, Nat.mul_comm (a + b) ((a + b) ^ S.card)]

private lemma tilted_2col_tail {n : ℕ} (v : Fin n) (S : Finset (Fin n)) (hv : v ∉ S)
    (m a b : ℕ) (hab : a ≤ b) (hm : m ≤ S.card) :
    let : Fintype (Fin n → Fin 2) := Fintype.ofEquiv (Fin (2 ^ n)) (finFunEquivFin n 2).symm
    (Finset.univ.filter (fun χ : Fin n → Fin 2 => (S.filter (fun w => χ w = χ v)).card < m)).card *
      (a ^ m * b ^ (S.card - m)) * 2 ^ S.card ≤ (a + b) ^ S.card * 2 ^ n := by
  let : Fintype (Fin n → Fin 2) := Fintype.ofEquiv (Fin (2 ^ n)) (finFunEquivFin n 2).symm
  let Bad := Finset.univ.filter (fun χ : Fin n → Fin 2 => (S.filter (fun w => χ w = χ v)).card < m)
  have h1 : Bad.card * (a ^ m * b ^ (S.card - m)) ≤
      fsum Bad (fun χ => a ^ (S.filter (fun w => χ w = χ v)).card *
        b ^ (S.card - (S.filter (fun w => χ w = χ v)).card)) := by
    rw [← fsum_const]
    apply fsum_le_fsum
    intro χ hχ
    have hlt : (S.filter (fun w => χ w = χ v)).card ≤ m :=
      Nat.le_of_lt (Finset.mem_filter.mp hχ).2
    have hpa : a ^ m = a ^ (S.filter (fun w => χ w = χ v)).card *
        a ^ (m - (S.filter (fun w => χ w = χ v)).card) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hlt]
    have hpb : b ^ (S.card - (S.filter (fun w => χ w = χ v)).card) =
        b ^ (m - (S.filter (fun w => χ w = χ v)).card) * b ^ (S.card - m) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hpa, hpb, Nat.mul_assoc, Nat.mul_comm (a ^ (m - _)), ← Nat.mul_assoc]
    calc a ^ (S.filter (fun w => χ w = χ v)).card * b ^ (S.card - m) *
          a ^ (m - (S.filter (fun w => χ w = χ v)).card)
        ≤ a ^ (S.filter (fun w => χ w = χ v)).card * b ^ (S.card - m) *
          b ^ (m - (S.filter (fun w => χ w = χ v)).card) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab _)
      _ = a ^ (S.filter (fun w => χ w = χ v)).card *
          (b ^ (m - (S.filter (fun w => χ w = χ v)).card) * b ^ (S.card - m)) := by
          rw [Nat.mul_assoc, Nat.mul_comm (b ^ (S.card - m))]
  have h2 : fsum Bad (fun χ => a ^ (S.filter (fun w => χ w = χ v)).card *
        b ^ (S.card - (S.filter (fun w => χ w = χ v)).card)) ≤
      fsum (Finset.univ : Finset (Fin n → Fin 2)) (fun χ => a ^ (S.filter (fun w => χ w = χ v)).card *
        b ^ (S.card - (S.filter (fun w => χ w = χ v)).card)) := by
    have hdisj : Disjoint Bad (Finset.univ.filter (fun χ : Fin n → Fin 2 => ¬(S.filter (fun w => χ w = χ v)).card < m)) := by
      rw [Finset.disjoint_left]
      intro χ ha hb; exact (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp ha).2
    have hunion : (Finset.univ : Finset (Fin n → Fin 2)) =
        Bad ∪ Finset.univ.filter (fun χ : Fin n → Fin 2 => ¬(S.filter (fun w => χ w = χ v)).card < m) := by
      ext χ; simp only [Bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, true_iff]
      exact Classical.em _
    rw [hunion, fsum_union hdisj]; omega
  calc Bad.card * (a ^ m * b ^ (S.card - m)) * 2 ^ S.card
      ≤ fsum (Finset.univ : Finset (Fin n → Fin 2)) (fun χ => a ^ (S.filter (fun w => χ w = χ v)).card *
          b ^ (S.card - (S.filter (fun w => χ w = χ v)).card)) * 2 ^ S.card :=
        Nat.mul_le_mul_right _ (le_trans h1 h2)
    _ = (a + b) ^ S.card * 2 ^ n := tilted_2col_sum v S hv a b

private lemma nat_bernoulli_sub (M j : ℕ) (hj : j ≤ M) :
    (M - j) * M ^ j ≤ M * (M - 1) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hih := ih (by omega)
    rw [Nat.pow_succ, Nat.pow_succ]
    have h1 : (M - (j + 1)) * M ≤ (M - j) * (M - 1) := by
      have hL : (M - (j + 1)) * M = (M - j) * M - M := by
        have : M - (j + 1) = (M - j) - 1 := by omega
        rw [this, Nat.sub_mul, Nat.one_mul]
      have hR : (M - j) * (M - 1) = (M - j) * M - (M - j) := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      rw [hL, hR]; omega
    calc (M - (j + 1)) * (M ^ j * M)
        = ((M - (j + 1)) * M) * M ^ j := by
          rw [Nat.mul_assoc, Nat.mul_comm (M ^ j) M, ← Nat.mul_assoc]
      _ ≤ ((M - j) * (M - 1)) * M ^ j := Nat.mul_le_mul_right _ h1
      _ = ((M - j) * M ^ j) * (M - 1) := by
          rw [Nat.mul_assoc, Nat.mul_comm (M - 1) (M ^ j), ← Nat.mul_assoc]
      _ ≤ (M * (M - 1) ^ j) * (M - 1) := Nat.mul_le_mul_right _ hih
      _ = M * ((M - 1) ^ j * (M - 1)) := Nat.mul_assoc _ _ _

private lemma claim4_arith {r t m : ℕ} (ht : 9 ≤ t) (hr_lt : r < 8 * t ^ 3)
    (hm_le : 2 * m + 8 * t ^ 2 ≤ r) :
    (r ^ 3 + 2) * (t ^ 2) ^ m * t ^ (r - 2 * m) < (t ^ 2 - 1) ^ m * (t + 1) ^ (r - 2 * m) := by
  let d := r - 2 * m
  have hd : 8 * t ^ 2 ≤ d := by omega
  have hm4 : m ≤ 4 * t ^ 3 := by omega
  have hbern1 : (t - 1) * (t ^ 2) ^ t ≤ t * (t ^ 2 - 1) ^ t := by
    have h := nat_bernoulli_sub (t ^ 2) t (by rw [Nat.pow_two]; exact Nat.le_mul_self t)
    have hsub : t ^ 2 - t = t * (t - 1) := by
      rw [Nat.pow_two, Nat.mul_sub_left_distrib, Nat.mul_one]
    rw [hsub] at h
    have h' : t * ((t - 1) * (t ^ 2) ^ t) ≤ t * (t * (t ^ 2 - 1) ^ t) := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.pow_two]; exact h
    exact Nat.le_of_mul_le_mul_left h' (by omega)
  have hstep2 : (t - 1) ^ (4 * t ^ 2) * (t ^ 2) ^ m ≤ t ^ (4 * t ^ 2) * (t ^ 2 - 1) ^ m := by
    have hp := Nat.pow_le_pow_left hbern1 (4 * t ^ 2)
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul (t ^ 2), ← Nat.pow_mul (t ^ 2 - 1)] at hp
    have hexp : t * (4 * t ^ 2) = 4 * t ^ 3 := by
      rw [Nat.pow_succ t 2, Nat.mul_comm t (4 * t ^ 2), Nat.mul_assoc]
    rw [hexp] at hp
    have hsplit1 : (t ^ 2) ^ (4 * t ^ 3) = (t ^ 2) ^ m * (t ^ 2) ^ (4 * t ^ 3 - m) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hm4]
    have hsplit2 : (t ^ 2 - 1) ^ (4 * t ^ 3) = (t ^ 2 - 1) ^ m * (t ^ 2 - 1) ^ (4 * t ^ 3 - m) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hm4]
    rw [hsplit1, hsplit2] at hp
    have hle_tail : (t ^ 2 - 1) ^ (4 * t ^ 3 - m) ≤ (t ^ 2) ^ (4 * t ^ 3 - m) :=
      Nat.pow_le_pow_left (by omega) _
    have hhp : ((t - 1) ^ (4 * t ^ 2) * (t ^ 2) ^ m) * (t ^ 2) ^ (4 * t ^ 3 - m) ≤
        (t ^ (4 * t ^ 2) * (t ^ 2 - 1) ^ m) * (t ^ 2) ^ (4 * t ^ 3 - m) := by
      calc ((t - 1) ^ (4 * t ^ 2) * (t ^ 2) ^ m) * (t ^ 2) ^ (4 * t ^ 3 - m)
          = (t - 1) ^ (4 * t ^ 2) * ((t ^ 2) ^ m * (t ^ 2) ^ (4 * t ^ 3 - m)) := Nat.mul_assoc _ _ _
        _ ≤ t ^ (4 * t ^ 2) * ((t ^ 2 - 1) ^ m * (t ^ 2 - 1) ^ (4 * t ^ 3 - m)) := hp
        _ = (t ^ (4 * t ^ 2) * (t ^ 2 - 1) ^ m) * (t ^ 2 - 1) ^ (4 * t ^ 3 - m) := (Nat.mul_assoc _ _ _).symm
        _ ≤ (t ^ (4 * t ^ 2) * (t ^ 2 - 1) ^ m) * (t ^ 2) ^ (4 * t ^ 3 - m) :=
            Nat.mul_le_mul_left _ hle_tail
    exact Nat.le_of_mul_le_mul_right hhp (Nat.pow_pos (Nat.pow_pos (by omega)))
  have hstep3 : (t - 1) ^ (4 * t) * (t ^ 2) ^ (4 * t ^ 2) ≤ t ^ (4 * t) * (t ^ 2 - 1) ^ (4 * t ^ 2) := by
    have hp := Nat.pow_le_pow_left hbern1 (4 * t)
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul (t ^ 2), ← Nat.pow_mul (t ^ 2 - 1)] at hp
    have hexp2 : t * (4 * t) = 4 * t ^ 2 := by
      rw [Nat.pow_two, Nat.mul_comm t (4 * t), Nat.mul_assoc]
    rw [hexp2] at hp
    exact hp
  have hstep4 : (t - 1) ^ 4 * (t ^ 2) ^ (4 * t) ≤ t ^ 4 * (t ^ 2 - 1) ^ (4 * t) := by
    have hp := Nat.pow_le_pow_left hbern1 4
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul (t ^ 2), ← Nat.pow_mul (t ^ 2 - 1)] at hp
    rw [Nat.mul_comm t 4] at hp
    exact hp
  have h52t : 5 * t ^ t ≤ 2 * (t + 1) ^ t := by
    have hbin3 : ∀ j : ℕ, 3 ≤ j →
        6 * t ^ j + 6 * j * t ^ (j - 1) + 3 * j * (j - 1) * t ^ (j - 2) +
          j * (j - 1) * (j - 2) * t ^ (j - 3) ≤ 6 * (t + 1) ^ j := by
      intro j hj
      induction j with
      | zero => omega
      | succ j ih =>
        by_cases hj3 : j = 2
        · subst hj3
          have hcube : (t + 1) ^ 3 = t ^ 3 + 3 * t ^ 2 + 3 * t + 1 := by
            have hsq : (t + 1) ^ 2 = t ^ 2 + 2 * t + 1 := by
              rw [Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
            calc (t + 1) ^ 3 = (t + 1) ^ 2 * (t + 1) := Nat.pow_succ (t + 1) 2
              _ = (t ^ 2 + 2 * t + 1) * t + (t ^ 2 + 2 * t + 1) := by rw [hsq, Nat.mul_add, Nat.mul_one]
              _ = t ^ 2 * t + 2 * (t * t) + t + (t ^ 2 + 2 * t + 1) := by
                  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_assoc 2 t t]
              _ = t ^ 3 + 3 * t ^ 2 + 3 * t + 1 := by
                  rw [← Nat.pow_succ t 2, ← Nat.pow_two t]; change t ^ 3 + 2 * t ^ 2 + t + (t ^ 2 + 2 * t + 1) = _; omega
          change 6 * t ^ 3 + 6 * 3 * t ^ 2 + 3 * 3 * 2 * t ^ 1 + 3 * 2 * 1 * t ^ 0 ≤ 6 * (t + 1) ^ 3
          rw [Nat.pow_one, Nat.pow_zero, hcube]; omega
        · have hj_ge : 3 ≤ j := by omega
          have hih := ih hj_ge
          have hmul := Nat.mul_le_mul_right (t + 1) hih
          have hp1 : t ^ (j + 1) = t ^ j * t := Nat.pow_succ t j
          have hp2 : t ^ j = t ^ (j - 1) * t := by
            have : j = (j - 1) + 1 := by omega
            conv_lhs => rw [this, Nat.pow_succ]
          have hp3 : t ^ (j - 1) = t ^ (j - 2) * t := by
            have : j - 1 = (j - 2) + 1 := by omega
            conv_lhs => rw [this, Nat.pow_succ]
          have hp4 : t ^ (j - 2) = t ^ (j - 3) * t := by
            have : j - 2 = (j - 3) + 1 := by omega
            conv_lhs => rw [this, Nat.pow_succ]
          have hs1 : j + 1 - 1 = j := by omega
          have hs2 : j + 1 - 2 = j - 1 := by omega
          have hs3 : j + 1 - 3 = j - 2 := by omega
          rw [hs1, hs2, hs3]
          have hexp : 6 * t ^ (j + 1) + 6 * (j + 1) * t ^ j + 3 * (j + 1) * j * t ^ (j - 1) +
              (j + 1) * j * (j - 1) * t ^ (j - 2) ≤
              (6 * t ^ j + 6 * j * t ^ (j - 1) + 3 * j * (j - 1) * t ^ (j - 2) +
                j * (j - 1) * (j - 2) * t ^ (j - 3)) * (t + 1) := by
            have hRHS : (6 * t ^ j + 6 * j * t ^ (j - 1) + 3 * j * (j - 1) * t ^ (j - 2) +
                j * (j - 1) * (j - 2) * t ^ (j - 3)) * (t + 1) =
                6 * t ^ (j + 1) + (6 + 6 * j) * t ^ j + (6 * j + 3 * j * (j - 1)) * t ^ (j - 1) +
                  (3 * j * (j - 1) + j * (j - 1) * (j - 2)) * t ^ (j - 2) +
                  j * (j - 1) * (j - 2) * t ^ (j - 3) := by
              rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.add_mul, Nat.add_mul,
                Nat.mul_assoc 6 (t ^ j) t, ← hp1,
                Nat.mul_assoc (6 * j) (t ^ (j - 1)) t, ← hp2,
                Nat.mul_assoc (3 * j * (j - 1)) (t ^ (j - 2)) t, ← hp3,
                Nat.mul_assoc (j * (j - 1) * (j - 2)) (t ^ (j - 3)) t, ← hp4]
              rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
              omega
            rw [hRHS]
            have hc1 : 6 * (j + 1) = 6 + 6 * j := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
            have hc2 : 3 * (j + 1) * j = 6 * j + 3 * j * (j - 1) := by
              have hms : j = (j - 1) + 1 := by omega
              have hsq : j * j = j * (j - 1) + j := by
                calc j * j = j * ((j - 1) + 1) := by rw [← hms]
                  _ = j * (j - 1) + j := by rw [Nat.mul_add, Nat.mul_one]
              rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.mul_assoc, hsq, Nat.mul_add, ← Nat.mul_assoc 3 j (j - 1)]
              omega
            have hc3 : (j + 1) * j * (j - 1) = 3 * j * (j - 1) + j * (j - 1) * (j - 2) := by
              have h1 : (j + 1) * (j * (j - 1)) = ((j - 2) + 3) * (j * (j - 1)) := by
                congr 1; omega
              rw [Nat.mul_assoc, h1, Nat.add_mul, Nat.mul_comm (j - 2) (j * (j - 1)), ← Nat.mul_assoc]
              omega
            rw [hc1, hc2, hc3]; omega
          have hR2 : 6 * (t + 1) ^ j * (t + 1) = 6 * (t + 1) ^ (j + 1) := by
            rw [Nat.pow_succ, Nat.mul_assoc]
          rw [← hR2]
          exact le_trans hexp hmul
    have h := hbin3 t (by omega)
    have hp1 : t ^ t = t ^ (t - 1) * t := by
      have hts : t = (t - 1) + 1 := by omega
      calc t ^ t = t ^ ((t - 1) + 1) := by rw [← hts]
        _ = t ^ (t - 1) * t := Nat.pow_succ t (t - 1)
    have hp2 : t ^ (t - 1) = t ^ (t - 2) * t := by
      have : t - 1 = (t - 2) + 1 := by omega
      conv_lhs => rw [this, Nat.pow_succ]
    have hp3 : t ^ (t - 2) = t ^ (t - 3) * t := by
      have : t - 2 = (t - 3) + 1 := by omega
      conv_lhs => rw [this, Nat.pow_succ]
    have h15 : 15 * t ^ t ≤ 6 * t ^ t + 6 * t * t ^ (t - 1) + 3 * t * (t - 1) * t ^ (t - 2) +
        t * (t - 1) * (t - 2) * t ^ (t - 3) := by
      have ha : 6 * t * t ^ (t - 1) = 6 * t ^ t := by
        rw [Nat.mul_assoc, Nat.mul_comm t (t ^ (t - 1)), ← hp1]
      have hb : 3 * t * (t - 1) * t ^ (t - 2) = 3 * (t - 1) * t ^ (t - 1) := by
        rw [Nat.mul_assoc 3 t (t - 1), Nat.mul_comm t (t - 1), ← Nat.mul_assoc 3 (t - 1) t,
          Nat.mul_assoc (3 * (t - 1)) t (t ^ (t - 2)), Nat.mul_comm t (t ^ (t - 2)), ← hp2]
      have hc : t * (t - 1) * (t - 2) * t ^ (t - 3) = (t - 1) * (t - 2) * t ^ (t - 2) := by
        rw [Nat.mul_assoc t (t - 1) (t - 2), Nat.mul_comm t ((t - 1) * (t - 2)),
          Nat.mul_assoc ((t - 1) * (t - 2)) t (t ^ (t - 3)), Nat.mul_comm t (t ^ (t - 3)), ← hp3]
      rw [ha, hb, hc]
      have hsq : 3 * t ^ t = 3 * t * t * t ^ (t - 2) := by
        rw [hp1, hp2]; ac_rfl
      have hmid : 3 * (t - 1) * t ^ (t - 1) = 3 * (t - 1) * t * t ^ (t - 2) := by
        rw [hp2]; ac_rfl
      have h15_eq : 15 * t ^ t = 6 * t ^ t + 6 * t ^ t + 3 * t ^ t := by omega
      rw [h15_eq, hsq, hmid]
      have hcoef : 3 * t * t ≤ 3 * (t - 1) * t + (t - 1) * (t - 2) := by
        have h1 : 3 * t * t = 3 * (t - 1) * t + 3 * t := by
          have hts : t = (t - 1) + 1 := by omega
          calc 3 * t * t = 3 * ((t - 1) + 1) * t := by rw [← hts]
            _ = 3 * (t - 1) * t + 3 * t := by rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
        have h2 : 3 * t ≤ (t - 1) * (t - 2) := by
          have : (t - 1) * (t - 2) ≥ 8 * (t - 2) := Nat.mul_le_mul_right (t - 2) (by omega)
          omega
        omega
      have := Nat.mul_le_mul_right (t ^ (t - 2)) hcoef
      rw [Nat.add_mul] at this
      omega
    have h15' : 3 * (5 * t ^ t) ≤ 3 * (2 * (t + 1) ^ t) := by omega
    exact Nat.le_of_mul_le_mul_left h15' (by omega)
  have hmain_t : ∀ u : ℕ, 9 ≤ u →
      513 * u ^ 9 * u ^ 4 * 2 ^ (4 * (u - 1)) < (u - 1) ^ 4 * 5 ^ (4 * (u - 1)) := by
    intro u hu
    induction u with
    | zero => omega
    | succ u ih =>
      by_cases hu8 : u = 8
      · subst hu8; decide
      · have hu9 : 9 ≤ u := by omega
        have hih := ih hu9
        have hsub0 : u + 1 - 1 = u := by omega
        have hsub4 : 4 * u = 4 * (u - 1) + 4 := by omega
        rw [hsub0, hsub4, Nat.pow_add, Nat.pow_add]
        have h13 : (u + 1) ^ 9 * (u + 1) ^ 4 = (u + 1) ^ 13 := (Nat.pow_add _ 9 4).symm
        have hu13 : u ^ 9 * u ^ 4 = u ^ 13 := (Nat.pow_add _ 9 4).symm
        have hstep_u : 16 * (u + 1) ^ 13 ≤ 625 * u ^ 13 := by
          have h910 : 9 * (u + 1) ≤ 10 * u := by omega
          have hp13 := Nat.pow_le_pow_left h910 13
          rw [Nat.mul_pow, Nat.mul_pow] at hp13
          have hnum : 16 * 10 ^ 13 ≤ 625 * 9 ^ 13 := by decide
          have h1 : 9 ^ 13 * (16 * (u + 1) ^ 13) ≤ 9 ^ 13 * (625 * u ^ 13) := by
            calc 9 ^ 13 * (16 * (u + 1) ^ 13)
                = 16 * (9 ^ 13 * (u + 1) ^ 13) := by ac_rfl
              _ ≤ 16 * (10 ^ 13 * u ^ 13) := Nat.mul_le_mul_left 16 hp13
              _ = (16 * 10 ^ 13) * u ^ 13 := (Nat.mul_assoc _ _ _).symm
              _ ≤ (625 * 9 ^ 13) * u ^ 13 := Nat.mul_le_mul_right _ hnum
              _ = 9 ^ 13 * (625 * u ^ 13) := by rw [Nat.mul_comm 625 (9 ^ 13), Nat.mul_assoc]
          exact Nat.le_of_mul_le_mul_left h1 (by decide)
        have hmono : (u - 1) ^ 4 ≤ u ^ 4 := Nat.pow_le_pow_left (by omega) 4
        have h24 : 2 ^ 4 = 16 := by decide
        have h54 : 5 ^ 4 = 625 := by decide
        rw [h24, h54]
        calc 513 * (u + 1) ^ 9 * (u + 1) ^ 4 * (2 ^ (4 * (u - 1)) * 16)
            = (513 * (16 * (u + 1) ^ 13)) * 2 ^ (4 * (u - 1)) := by
              rw [Nat.mul_assoc 513, h13]; ac_rfl
          _ ≤ (513 * (625 * u ^ 13)) * 2 ^ (4 * (u - 1)) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 513 hstep_u)
          _ = (513 * u ^ 9 * u ^ 4 * 2 ^ (4 * (u - 1))) * 625 := by
              rw [← hu13]; ac_rfl
          _ < ((u - 1) ^ 4 * 5 ^ (4 * (u - 1))) * 625 :=
              Nat.mul_lt_mul_of_pos_right hih (by decide)
          _ ≤ (u ^ 4 * 5 ^ (4 * (u - 1))) * 625 :=
              Nat.mul_le_mul_right 625 (Nat.mul_le_mul_right _ hmono)
          _ = u ^ 4 * (5 ^ (4 * (u - 1)) * 625) := Nat.mul_assoc _ _ _
  have hr3_lt : r ^ 3 + 2 ≤ 513 * t ^ 9 := by
    have hr3 : r ^ 3 ≤ (8 * t ^ 3) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    rw [Nat.mul_pow, ← Nat.pow_mul] at hr3
    have ht9 : 2 ≤ t ^ 9 := by
      have : 9 ^ 9 ≤ t ^ 9 := Nat.pow_le_pow_left ht 9
      have : 2 ≤ 9 ^ 9 := by decide
      omega
    have h83 : 8 ^ 3 = 512 := by decide
    have h33 : 3 * 3 = 9 := rfl
    rw [h83, h33] at hr3; omega
  have hpow52 : 5 ^ (4 * (t - 1)) * t ^ (4 * t * (t - 1)) ≤
      2 ^ (4 * (t - 1)) * (t + 1) ^ (4 * t * (t - 1)) := by
    have hp := Nat.pow_le_pow_left h52t (4 * (t - 1))
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hp
    have hexp : t * (4 * (t - 1)) = 4 * t * (t - 1) := by
      rw [← Nat.mul_assoc, Nat.mul_comm t 4]
    rw [hexp] at hp
    exact hp
  have hd_reduce : (r ^ 3 + 2) * (t ^ 2) ^ m * t ^ (8 * t ^ 2) <
      (t ^ 2 - 1) ^ m * (t + 1) ^ (8 * t ^ 2) →
      (r ^ 3 + 2) * (t ^ 2) ^ m * t ^ d < (t ^ 2 - 1) ^ m * (t + 1) ^ d := by
    intro h8
    have hd1 : t ^ d = t ^ (8 * t ^ 2) * t ^ (d - 8 * t ^ 2) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hd]
    have hd2 : (t + 1) ^ d = (t + 1) ^ (8 * t ^ 2) * (t + 1) ^ (d - 8 * t ^ 2) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hd]
    rw [hd1, hd2, ← Nat.mul_assoc, ← Nat.mul_assoc]
    have hlt := Nat.mul_lt_mul_of_pos_right h8 (Nat.pow_pos (n := d - 8 * t ^ 2) (by omega : 0 < t))
    exact lt_of_lt_of_le hlt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  apply hd_reduce
  have hexp8 : 8 * t ^ 2 = 4 * t ^ 2 + (4 * t + 4 * t * (t - 1)) := by
    have h1 : 4 * t + 4 * t * (t - 1) = 4 * t ^ 2 := by
      have : 4 * t * (t - 1) + 4 * t = 4 * t * t := by
        have ht1 : t = (t - 1) + 1 := by omega
        calc 4 * t * (t - 1) + 4 * t = 4 * t * ((t - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ = 4 * t * t := by rw [← ht1]
      rw [Nat.pow_two, ← Nat.mul_assoc]; omega
    omega
  have hdiffsq : (t - 1) * (t + 1) = t ^ 2 - 1 := by
    rw [Nat.pow_two, Nat.mul_add, Nat.mul_one, Nat.sub_mul, Nat.one_mul]
    have : t ≤ t * t := Nat.le_mul_self t
    omega
  have hpow_8t2 : (t ^ 2) ^ (4 * t ^ 2) = t ^ (8 * t ^ 2) := by
    rw [← Nat.pow_mul]; congr 1; omega
  have hpow_8t : (t ^ 2) ^ (4 * t) = t ^ (8 * t) := by
    rw [← Nat.pow_mul]; congr 1; omega
  rw [hpow_8t2] at hstep3
  rw [hpow_8t] at hstep4
  have hprod12 := Nat.mul_le_mul hstep2 hstep3
  have hprod123 := Nat.mul_le_mul hprod12 hstep4
  have hprod1234 := Nat.mul_le_mul hprod123 hpow52
  have hL_eq : ((t - 1) ^ (4 * t ^ 2) * (t ^ 2) ^ m * ((t - 1) ^ (4 * t) * t ^ (8 * t ^ 2)) *
      ((t - 1) ^ 4 * t ^ (8 * t)) * (5 ^ (4 * (t - 1)) * t ^ (4 * t * (t - 1)))) =
      ((t - 1) ^ 4 * 5 ^ (4 * (t - 1))) *
        (((t - 1) ^ (4 * t ^ 2) * (t - 1) ^ (4 * t) * t ^ (4 * t ^ 2 + 4 * t)) *
          ((t ^ 2) ^ m * t ^ (8 * t ^ 2))) := by
    have hte : t ^ (8 * t ^ 2) * t ^ (8 * t) * t ^ (4 * t * (t - 1)) =
        t ^ (4 * t ^ 2 + 4 * t) * t ^ (8 * t ^ 2) := by
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
      congr 1
      have h1 : 4 * t * (t - 1) + 4 * t = 4 * t ^ 2 := by
        have ht1 : t = (t - 1) + 1 := by omega
        have : 4 * t * (t - 1) + 4 * t = 4 * t * t := by
          calc 4 * t * (t - 1) + 4 * t = 4 * t * ((t - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
            _ = 4 * t * t := by rw [← ht1]
        rw [Nat.pow_two, ← Nat.mul_assoc]; exact this
      omega
    calc ((t - 1) ^ (4 * t ^ 2) * (t ^ 2) ^ m * ((t - 1) ^ (4 * t) * t ^ (8 * t ^ 2)) *
          ((t - 1) ^ 4 * t ^ (8 * t)) * (5 ^ (4 * (t - 1)) * t ^ (4 * t * (t - 1))))
        = ((t - 1) ^ 4 * 5 ^ (4 * (t - 1))) *
          ((t - 1) ^ (4 * t ^ 2) * (t - 1) ^ (4 * t) *
            ((t ^ 2) ^ m * (t ^ (8 * t ^ 2) * t ^ (8 * t) * t ^ (4 * t * (t - 1))))) := by ac_rfl
      _ = ((t - 1) ^ 4 * 5 ^ (4 * (t - 1))) *
          (((t - 1) ^ (4 * t ^ 2) * (t - 1) ^ (4 * t) * t ^ (4 * t ^ 2 + 4 * t)) *
            ((t ^ 2) ^ m * t ^ (8 * t ^ 2))) := by rw [hte]; ac_rfl
  have hR_eq : (t ^ (4 * t ^ 2) * (t ^ 2 - 1) ^ m * (t ^ (4 * t) * (t ^ 2 - 1) ^ (4 * t ^ 2)) *
      (t ^ 4 * (t ^ 2 - 1) ^ (4 * t)) * (2 ^ (4 * (t - 1)) * (t + 1) ^ (4 * t * (t - 1)))) =
      (t ^ 4 * 2 ^ (4 * (t - 1))) *
        (((t - 1) ^ (4 * t ^ 2) * (t - 1) ^ (4 * t) * t ^ (4 * t ^ 2 + 4 * t)) *
          ((t ^ 2 - 1) ^ m * (t + 1) ^ (8 * t ^ 2))) := by
    have hd1 : (t ^ 2 - 1) ^ (4 * t ^ 2) = (t - 1) ^ (4 * t ^ 2) * (t + 1) ^ (4 * t ^ 2) := by
      rw [← Nat.mul_pow, hdiffsq]
    have hd2 : (t ^ 2 - 1) ^ (4 * t) = (t - 1) ^ (4 * t) * (t + 1) ^ (4 * t) := by
      rw [← Nat.mul_pow, hdiffsq]
    have htp : t ^ (4 * t ^ 2) * t ^ (4 * t) = t ^ (4 * t ^ 2 + 4 * t) := (Nat.pow_add t _ _).symm
    have htp1 : (t + 1) ^ (4 * t ^ 2) * (t + 1) ^ (4 * t) * (t + 1) ^ (4 * t * (t - 1)) =
        (t + 1) ^ (8 * t ^ 2) := by
      rw [← Nat.pow_add, ← Nat.pow_add, hexp8, Nat.add_assoc]
    rw [hd1, hd2]
    calc t ^ (4 * t ^ 2) * (t ^ 2 - 1) ^ m *
          (t ^ (4 * t) * ((t - 1) ^ (4 * t ^ 2) * (t + 1) ^ (4 * t ^ 2))) *
          (t ^ 4 * ((t - 1) ^ (4 * t) * (t + 1) ^ (4 * t))) *
          (2 ^ (4 * (t - 1)) * (t + 1) ^ (4 * t * (t - 1)))
        = (t ^ 4 * 2 ^ (4 * (t - 1))) *
          (((t - 1) ^ (4 * t ^ 2) * (t - 1) ^ (4 * t) * (t ^ (4 * t ^ 2) * t ^ (4 * t))) *
            ((t ^ 2 - 1) ^ m * ((t + 1) ^ (4 * t ^ 2) * (t + 1) ^ (4 * t) * (t + 1) ^ (4 * t * (t - 1))))) := by
            ac_rfl
      _ = (t ^ 4 * 2 ^ (4 * (t - 1))) *
          (((t - 1) ^ (4 * t ^ 2) * (t - 1) ^ (4 * t) * t ^ (4 * t ^ 2 + 4 * t)) *
            ((t ^ 2 - 1) ^ m * (t + 1) ^ (8 * t ^ 2))) := by rw [htp, htp1]
  rw [hL_eq, hR_eq] at hprod1234
  let C := (t - 1) ^ (4 * t ^ 2) * (t - 1) ^ (4 * t) * t ^ (4 * t ^ 2 + 4 * t)
  have hCpos : 0 < C :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega))
  have hmt := hmain_t t ht
  have hlt_coef : (r ^ 3 + 2) * (t ^ 4 * 2 ^ (4 * (t - 1))) < (t - 1) ^ 4 * 5 ^ (4 * (t - 1)) := by
    calc (r ^ 3 + 2) * (t ^ 4 * 2 ^ (4 * (t - 1)))
        ≤ (513 * t ^ 9) * (t ^ 4 * 2 ^ (4 * (t - 1))) := Nat.mul_le_mul_right _ hr3_lt
      _ = 513 * t ^ 9 * t ^ 4 * 2 ^ (4 * (t - 1)) := by ac_rfl
      _ < (t - 1) ^ 4 * 5 ^ (4 * (t - 1)) := hmt
  have hpos_m : 0 < C * ((t ^ 2) ^ m * t ^ (8 * t ^ 2)) :=
    Nat.mul_pos hCpos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
  have hchain : (t ^ 4 * 2 ^ (4 * (t - 1))) * C * ((r ^ 3 + 2) * (t ^ 2) ^ m * t ^ (8 * t ^ 2)) <
      (t ^ 4 * 2 ^ (4 * (t - 1))) * C * ((t ^ 2 - 1) ^ m * (t + 1) ^ (8 * t ^ 2)) := by
    calc (t ^ 4 * 2 ^ (4 * (t - 1))) * C * ((r ^ 3 + 2) * (t ^ 2) ^ m * t ^ (8 * t ^ 2))
        = ((r ^ 3 + 2) * (t ^ 4 * 2 ^ (4 * (t - 1)))) * (C * ((t ^ 2) ^ m * t ^ (8 * t ^ 2))) := by ac_rfl
      _ < ((t - 1) ^ 4 * 5 ^ (4 * (t - 1))) * (C * ((t ^ 2) ^ m * t ^ (8 * t ^ 2))) :=
          Nat.mul_lt_mul_of_pos_right hlt_coef hpos_m
      _ ≤ (t ^ 4 * 2 ^ (4 * (t - 1))) * (C * ((t ^ 2 - 1) ^ m * (t + 1) ^ (8 * t ^ 2))) := hprod1234
      _ = (t ^ 4 * 2 ^ (4 * (t - 1))) * C * ((t ^ 2 - 1) ^ m * (t + 1) ^ (8 * t ^ 2)) := (Nat.mul_assoc _ _ _).symm
  exact Nat.lt_of_mul_lt_mul_left hchain

private lemma split_large_ce {k r s : ℕ} (hk : 1 ≤ k) (hs : 8 ≤ s)
    (hr_lo : 8 * s ^ 3 ≤ r) (hr_hi : r < 8 * (s + 1) ^ 3) (hkr : k ≤ r)
    (hih_prev : ∀ m, 0 < m → ∀ (B : Fin m → Fin m → Prop) [DecidableRel B],
      (∀ v, r - 1 ≤ (Finset.univ.filter (B v)).card) → PacksVDisj B k)
    (hih_split : ∀ m, 0 < m → ∀ (B : Fin m → Fin m → Prop) [DecidableRel B],
      (∀ v, r / 2 - 4 * (s + 1) ^ 2 ≤ (Finset.univ.filter (B v)).card) →
      PacksVDisj B ((k + 2) / 2)) :
    ¬HasCE k r := by
  intro hce
  have hr2 : 2 ≤ r := by
    have : 8 * 8 ^ 3 ≤ 8 * s ^ 3 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hs 3)
    omega
  obtain ⟨n, _hn, A, hdec, hA_exact, hA_loopless, hn_ge, hn_le, hA_no⟩ :=
    min_ce_props k r hk hr2 hih_prev hce
  let : DecidableRel A := hdec
  let : Fintype (Fin n → Fin 2) := Fintype.ofEquiv (Fin (2 ^ n)) (finFunEquivFin n 2).symm
  let t := s + 1
  have ht : 9 ≤ t := by omega
  let m := r / 2 - 4 * t ^ 2
  have hm_pos : 1 ≤ m := by
    have hst : (s + 1) ^ 2 < s ^ 3 := by
      have h1 : (s + 1) ^ 2 = s * s + 2 * s + 1 := by
        rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      have h2 : s ^ 3 = s * (s * s) := by rw [Nat.pow_succ, Nat.pow_two, Nat.mul_comm]
      have h3 : 8 * (s * s) ≤ s * (s * s) := Nat.mul_le_mul_right (s * s) hs
      have h4 : 8 * s ≤ s * s := Nat.mul_le_mul_right s hs
      omega
    dsimp only [m, t]; omega
  have hm_le : 2 * m + 8 * t ^ 2 ≤ r := by omega
  let BadV : Fin n → (Fin n → Fin 2) → Prop :=
    fun v χ => (Finset.univ.filter (fun w => A v w ∧ χ w = χ v)).card < m
  let Mono : Fin 2 → (Fin n → Fin 2) → Prop := fun c χ => ∀ v, χ v = c
  have hMono_card : ∀ c : Fin 2, (Finset.univ.filter (Mono c)).card = 1 := by
    intro c
    have : Finset.univ.filter (Mono c) = {fun _ => c} := by
      ext χ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Mono]
      exact ⟨fun h => funext h, fun h v => congrFun h v⟩
    rw [this, Finset.card_singleton]
  let AllBad := Finset.univ.filter (fun χ : Fin n → Fin 2 =>
    (∃ v ∈ (Finset.univ : Finset (Fin n)), BadV v χ) ∨
    (∃ c ∈ (Finset.univ : Finset (Fin 2)), Mono c χ))
  have hAllBad_lt : AllBad.card < 2 ^ n := by
    have hsub : AllBad ⊆
        Finset.univ.filter (fun χ => ∃ v ∈ (Finset.univ : Finset (Fin n)), BadV v χ) ∪
        Finset.univ.filter (fun χ => ∃ c ∈ (Finset.univ : Finset (Fin 2)), Mono c χ) := by
      intro χ hχ
      rw [Finset.mem_filter] at hχ
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hχ.2 with h1 | h2
      · exact Or.inl ⟨Finset.mem_univ _, h1⟩
      · exact Or.inr ⟨Finset.mem_univ _, h2⟩
    have h1 := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have h2 := card_filter_exists_le (Finset.univ : Finset (Fin n)) BadV
    have h3 := card_filter_exists_le (Finset.univ : Finset (Fin 2)) Mono
    have h3' : fsum (Finset.univ : Finset (Fin 2)) (fun c => (Finset.univ.filter (Mono c)).card) = 2 := by
      have : fsum (Finset.univ : Finset (Fin 2)) (fun c => (Finset.univ.filter (Mono c)).card) =
          fsum (Finset.univ : Finset (Fin 2)) (fun _ => 1) := by congr 1; ext c; exact hMono_card c
      rw [this, fsum_const, Finset.card_univ, Fintype.card_fin]
    have htail_each : ∀ v : Fin n,
        (Finset.univ.filter (BadV v)).card * ((t ^ 2 - 1) ^ m * (t + 1) ^ (r - 2 * m)) ≤
          2 ^ n * ((t ^ 2) ^ m * t ^ (r - 2 * m)) := by
      intro v
      let Nv := Finset.univ.filter (A v)
      have hNv_card : Nv.card = r := hA_exact v
      have hv_not_mem : v ∉ Nv := by
        simp only [Nv, Finset.mem_filter, Finset.mem_univ, true_and]; exact hA_loopless v
      have hpt := tilted_2col_tail v Nv hv_not_mem m (t - 1) (t + 1) (by omega) (by rw [hNv_card]; omega)
      have heq_bad : Finset.univ.filter (BadV v) =
          Finset.univ.filter (fun χ : Fin n → Fin 2 => (Nv.filter (fun w => χ w = χ v)).card < m) := by
        ext χ; simp only [BadV, Finset.mem_filter, Finset.mem_univ, true_and]
        have : Finset.univ.filter (fun w => A v w ∧ χ w = χ v) = Nv.filter (fun w => χ w = χ v) := by
          ext w; simp [Nv]
        rw [this]
      dsimp only at hpt
      rw [← heq_bad, hNv_card] at hpt
      have hab_eq : (t - 1) + (t + 1) = 2 * t := by omega
      have hrm : r - m = m + (r - 2 * m) := by omega
      have hdiffsq : (t - 1) * (t + 1) = t ^ 2 - 1 := by
        rw [Nat.pow_two, Nat.mul_add, Nat.mul_one, Nat.sub_mul, Nat.one_mul]
        have : t ≤ t * t := Nat.le_mul_self t
        omega
      have hpow_l : (t - 1) ^ m * (t + 1) ^ (r - m) = (t ^ 2 - 1) ^ m * (t + 1) ^ (r - 2 * m) := by
        rw [hrm, Nat.pow_add, ← Nat.mul_assoc, ← Nat.mul_pow, hdiffsq]
      have hpow_r : (2 * t) ^ r = 2 ^ r * ((t ^ 2) ^ m * t ^ (r - 2 * m)) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_add]
        congr 2; omega
      rw [hab_eq, hpow_l, hpow_r] at hpt
      have hpt2 : (Finset.univ.filter (BadV v)).card * ((t ^ 2 - 1) ^ m * (t + 1) ^ (r - 2 * m)) * 2 ^ r ≤
          (2 ^ n * ((t ^ 2) ^ m * t ^ (r - 2 * m))) * 2 ^ r := by
        calc (Finset.univ.filter (BadV v)).card * ((t ^ 2 - 1) ^ m * (t + 1) ^ (r - 2 * m)) * 2 ^ r
            ≤ 2 ^ r * ((t ^ 2) ^ m * t ^ (r - 2 * m)) * 2 ^ n := hpt
          _ = (2 ^ n * ((t ^ 2) ^ m * t ^ (r - 2 * m))) * 2 ^ r := by ac_rfl
      exact Nat.le_of_mul_le_mul_right hpt2 (Nat.pow_pos (by decide))
    let W := (t ^ 2 - 1) ^ m * (t + 1) ^ (r - 2 * m)
    let U := (t ^ 2) ^ m * t ^ (r - 2 * m)
    have hsum_W : fsum (Finset.univ : Finset (Fin n)) (fun v => (Finset.univ.filter (BadV v)).card) * W ≤
        n * (2 ^ n * U) := by
      rw [Nat.mul_comm, ← fsum_mul_left]
      calc fsum (Finset.univ : Finset (Fin n)) (fun v => W * (Finset.univ.filter (BadV v)).card)
          ≤ fsum (Finset.univ : Finset (Fin n)) (fun _ => 2 ^ n * U) :=
            fsum_le_fsum _ (fun v _ => by rw [Nat.mul_comm]; exact htail_each v)
        _ = n * (2 ^ n * U) := by rw [fsum_const, Finset.card_univ, Fintype.card_fin]
    have hAll_W : AllBad.card * W ≤ n * (2 ^ n * U) + 2 * W := by
      have : AllBad.card ≤ fsum (Finset.univ : Finset (Fin n)) (fun v => (Finset.univ.filter (BadV v)).card) + 2 := by
        omega
      calc AllBad.card * W
          ≤ (fsum (Finset.univ : Finset (Fin n)) (fun v => (Finset.univ.filter (BadV v)).card) + 2) * W :=
            Nat.mul_le_mul_right W this
        _ = fsum (Finset.univ : Finset (Fin n)) (fun v => (Finset.univ.filter (BadV v)).card) * W + 2 * W :=
            Nat.add_mul _ _ _
        _ ≤ n * (2 ^ n * U) + 2 * W := Nat.add_le_add_right hsum_W _
    have hn_r3 : n ≤ r ^ 3 := by
      have h1 : r * (r - 1) + 1 ≤ r * r := by
        have : r * (r - 1) + r = r * r := by
          have hrs : r = (r - 1) + 1 := by omega
          calc r * (r - 1) + r = r * ((r - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
            _ = r * r := by rw [← hrs]
        omega
      calc n ≤ k * (r * (r - 1) + 1) := hn_le
        _ ≤ r * (r * r) := Nat.mul_le_mul hkr h1
        _ = r ^ 3 := by rw [Nat.pow_succ, Nat.pow_two, Nat.mul_comm]
    have harith := claim4_arith ht hr_hi hm_le
    have h2n_gt : n + 2 < 2 ^ n := by
      have hlin : ∀ j : ℕ, 3 ≤ j → j + 2 < 2 ^ j := by
        intro j hj
        induction j with
        | zero => omega
        | succ j ih =>
          by_cases hj2 : j = 2
          · subst hj2; decide
          · have := ih (by omega); rw [Nat.pow_succ]; omega
      exact hlin n (by omega)
    have hUW : (n + 2) * U < W := by
      have hle : (n + 2) * U ≤ (r ^ 3 + 2) * U := Nat.mul_le_mul_right U (by omega)
      exact lt_of_le_of_lt hle (by simpa [U, W, Nat.mul_assoc] using harith)
    have hfinal : n * (2 ^ n * U) + 2 * W < 2 ^ n * W := by
      have h2n_ge2 : 2 ≤ 2 ^ n := by omega
      have hsplit : 2 ^ n * W = (2 ^ n - 2) * W + 2 * W := by
        rw [← Nat.add_mul, Nat.sub_add_cancel h2n_ge2]
      rw [hsplit]
      have hkey : n * 2 ^ n < (2 ^ n - 2) * (n + 2) := by
        have h1 : (2 ^ n - 2) * (n + 2) + 2 * (n + 2) = 2 ^ n * (n + 2) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel h2n_ge2]
        have h2 : 2 ^ n * (n + 2) = n * 2 ^ n + 2 * 2 ^ n := by
          rw [Nat.mul_add, Nat.mul_comm (2 ^ n) n, Nat.mul_comm (2 ^ n) 2]
        omega
      have hlt : n * (2 ^ n * U) < (2 ^ n - 2) * W := by
        calc n * (2 ^ n * U) = (n * 2 ^ n) * U := (Nat.mul_assoc _ _ _).symm
          _ < ((2 ^ n - 2) * (n + 2)) * U :=
              Nat.mul_lt_mul_of_pos_right hkey (Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (by omega))) (Nat.pow_pos (by omega)))
          _ = (2 ^ n - 2) * ((n + 2) * U) := Nat.mul_assoc _ _ _
          _ ≤ (2 ^ n - 2) * W := Nat.mul_le_mul_left _ (Nat.le_of_lt hUW)
      omega
    exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hAll_W hfinal)
  have hgood : ∃ χ : Fin n → Fin 2, χ ∉ AllBad := by
    by_contra hnone
    have hall : AllBad = Finset.univ := by
      ext χ; simp only [Finset.mem_univ, iff_true]
      by_contra hnot; exact hnone ⟨χ, hnot⟩
    rw [hall, Finset.card_univ, card_finFun] at hAllBad_lt
    omega
  obtain ⟨χ, hχ⟩ := hgood
  have hχV : ∀ v : Fin n, m ≤ (Finset.univ.filter (fun w => A v w ∧ χ w = χ v)).card := by
    intro v
    by_contra hlt
    apply hχ; rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, Or.inl ⟨v, Finset.mem_univ _, Nat.lt_of_not_ge hlt⟩⟩
  have hχ_nonmono : ∀ c : Fin 2, ∃ v : Fin n, χ v = c := by
    intro c
    by_contra hno
    apply hχ; rw [Finset.mem_filter]
    let c' : Fin 2 := if c = 0 then 1 else 0
    refine ⟨Finset.mem_univ _, Or.inr ⟨c', Finset.mem_univ _, fun v => ?_⟩⟩
    have hvne : χ v ≠ c := fun h => hno ⟨v, h⟩
    have hvlt := (χ v).isLt
    have hclt := c.isLt
    by_cases hc0 : c = 0
    · subst hc0; simp only [c', ↓reduceIte]; apply Fin.ext
      have : (χ v).val ≠ 0 := fun h => hvne (Fin.ext h)
      omega
    · simp only [c', hc0, ↓reduceIte]; apply Fin.ext
      have hc1 : c.val = 1 := by
        have : c.val ≠ 0 := fun h => hc0 (Fin.ext h)
        omega
      have : (χ v).val ≠ 1 := fun h => hvne (Fin.ext (by omega))
      omega
  have hpack_c : ∀ c : Fin 2,
      ∃ (Ls : Fin ((k + 2) / 2) → ℕ) (_ : ∀ i, 0 < Ls i)
        (fs : ∀ i, Fin (Ls i) → Fin n),
        (∀ i, Function.Injective (fs i)) ∧
        (∀ i j, A (fs i j) (fs i (finRotate (Ls i) j))) ∧
        (∀ i j, χ (fs i j) = c) ∧
        (∀ i j, i ≠ j → Disjoint (Set.range (fs i)) (Set.range (fs j))) := by
    intro c
    let Sc := Finset.univ.filter (fun v : Fin n => χ v = c)
    obtain ⟨v0, hv0⟩ := hχ_nonmono c
    have hSc_pos : 0 < Sc.card := Finset.card_pos.mpr ⟨v0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩⟩
    obtain ⟨fS, hfS_inj, hfS_mem⟩ := finset_inj_fin Sc
    have hfS_surj : ∀ v ∈ Sc, ∃ i : Fin Sc.card, fS i = v := by
      have himg : Finset.univ.image fS = Sc := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          exact hfS_mem i
        · rw [Finset.card_image_of_injective _ hfS_inj, Finset.card_univ, Fintype.card_fin]
      intro v hv
      rw [← himg, Finset.mem_image] at hv
      rcases hv with ⟨i, _, hi⟩
      exact ⟨i, hi⟩
    let B : Fin Sc.card → Fin Sc.card → Prop := fun i j => A (fS i) (fS j)
    have hB_deg : ∀ i : Fin Sc.card, m ≤ (Finset.univ.filter (B i)).card := by
      intro i
      have hi_col : χ (fS i) = c := (Finset.mem_filter.mp (hfS_mem i)).2
      have hsub : Finset.univ.filter (fun w => A (fS i) w ∧ χ w = χ (fS i)) ⊆
          (Finset.univ.filter (B i)).image fS := by
        intro w hw
        rw [Finset.mem_filter] at hw
        have hwSc : w ∈ Sc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.2.2.trans hi_col⟩
        obtain ⟨j, rfl⟩ := hfS_surj w hwSc
        exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.2.1⟩, rfl⟩
      calc m ≤ (Finset.univ.filter (fun w => A (fS i) w ∧ χ w = χ (fS i))).card := hχV (fS i)
        _ ≤ ((Finset.univ.filter (B i)).image fS).card := Finset.card_le_card hsub
        _ = (Finset.univ.filter (B i)).card := Finset.card_image_of_injective _ hfS_inj
    obtain ⟨Ls, gs, hgs_prop, hgs_disj⟩ := hih_split Sc.card hSc_pos B hB_deg
    refine ⟨Ls, fun i => (hgs_prop i).1, fun i j => fS (gs i j),
      fun i a b hab => (hgs_prop i).2.1 (hfS_inj hab),
      fun i => (hgs_prop i).2.2,
      fun i j => (Finset.mem_filter.mp (hfS_mem (gs i j))).2,
      fun i j hij => ?_⟩
    rw [Set.disjoint_left]
    rintro x ⟨a, rfl⟩ ⟨b, hab⟩
    exact Set.disjoint_left.mp (hgs_disj i j hij) ⟨a, rfl⟩ ⟨b, hfS_inj hab⟩
  obtain ⟨L0, hL0, f0, hf0_inj, hf0_adj, hf0_col, hf0_disj⟩ := hpack_c 0
  obtain ⟨L1, hL1, f1, hf1_inj, hf1_adj, hf1_col, hf1_disj⟩ := hpack_c 1
  let h0 := (k + 2) / 2
  apply hA_no
  let Ls : Fin (k + 1) → ℕ := fun i =>
    if h : i.val < h0 then L0 ⟨i.val, h⟩ else L1 ⟨i.val - h0, by omega⟩
  have hLs : ∀ i, 0 < Ls i := by
    intro i; dsimp only [Ls]; split_ifs with h
    · exact hL0 ⟨i.val, h⟩
    · exact hL1 ⟨i.val - h0, by omega⟩
  let fs : ∀ i : Fin (k + 1), Fin (Ls i) → Fin n := fun i =>
    if h : i.val < h0 then fun j => f0 ⟨i.val, h⟩ (j.cast (by simp [Ls, h]))
    else fun j => f1 ⟨i.val - h0, by omega⟩ (j.cast (by simp [Ls, h]))
  refine ⟨Ls, fs, fun i => ⟨hLs i, ?_, ?_⟩, ?_⟩
  · intro a b hab
    dsimp only [fs] at hab
    split_ifs at hab with h
    · have h1 := hf0_inj _ hab; have h2 := congrArg Fin.val h1; exact Fin.ext h2
    · have h1 := hf1_inj _ hab; have h2 := congrArg Fin.val h1; exact Fin.ext h2
  · intro j
    dsimp only [fs]
    split_ifs with h <;> dsimp only
    · have hrot : (finRotate (Ls i) j).cast (by simp [Ls, h] : Ls i = L0 ⟨i.val, h⟩) =
          finRotate (L0 ⟨i.val, h⟩) (j.cast (by simp [Ls, h])) := by
        apply Fin.ext
        rw [Fin.val_cast, finRotate_val_eq (hLs i), finRotate_val_eq (hL0 _), Fin.val_cast]
        simp only [Ls, h, ↓reduceDIte]
      rw [hrot]; exact hf0_adj _ _
    · have hrot : (finRotate (Ls i) j).cast (by simp [Ls, h] : Ls i = L1 ⟨i.val - h0, by omega⟩) =
          finRotate (L1 ⟨i.val - h0, by omega⟩) (j.cast (by simp [Ls, h])) := by
        apply Fin.ext
        rw [Fin.val_cast, finRotate_val_eq (hLs i), finRotate_val_eq (hL1 _), Fin.val_cast]
        simp only [Ls, h, ↓reduceDIte]
      rw [hrot]; exact hf1_adj _ _
  · intro i j hij
    rw [Set.disjoint_left]
    rintro x ⟨a, rfl⟩ ⟨b, hab⟩
    dsimp only [fs] at hab ⊢
    by_cases hi : i.val < h0 <;> by_cases hj : j.val < h0
    · simp only [hi, hj, ↓reduceDIte] at hab
      have hne : (⟨i.val, hi⟩ : Fin h0) ≠ ⟨j.val, hj⟩ := fun h =>
        hij (Fin.ext (congrArg (@Fin.val h0) h))
      exact Set.disjoint_left.mp (hf0_disj _ _ hne) ⟨_, rfl⟩ ⟨_, hab⟩
    · simp only [hi, hj, ↓reduceDIte] at hab
      have h1 := hf0_col ⟨i.val, hi⟩ (a.cast (by simp [Ls, hi]))
      have h2 := hf1_col ⟨j.val - h0, by omega⟩ (b.cast (by simp [Ls, hj]))
      rw [hab] at h2; exact absurd (h1.symm.trans h2) (by decide)
    · simp only [hi, hj, ↓reduceDIte] at hab
      have h1 := hf1_col ⟨i.val - h0, by omega⟩ (a.cast (by simp [Ls, hi]))
      have h2 := hf0_col ⟨j.val, hj⟩ (b.cast (by simp [Ls, hj]))
      rw [hab] at h2; exact absurd (h1.symm.trans h2) (by decide)
    · simp only [hi, hj, ↓reduceDIte] at hab
      have hne : (⟨i.val - h0, by omega⟩ : Fin h0) ≠ ⟨j.val - h0, by omega⟩ := fun h => by
        have h1 := congrArg Fin.val h; dsimp only at h1; exact hij (Fin.ext (by omega))
      exact Set.disjoint_left.mp (hf1_disj _ _ hne) ⟨_, rfl⟩ ⟨_, hab⟩

-- Integer cube root via Nat.find
private noncomputable def icbrt (m : ℕ) : ℕ :=
  Nat.find (⟨m, by
    have h1 : (m + 1) ^ 3 = (m + 1) * ((m + 1) * (m + 1)) := by
      rw [Nat.pow_succ, Nat.pow_two, Nat.mul_comm]
    have h2 : m + 1 ≤ (m + 1) * ((m + 1) * (m + 1)) :=
      Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos m))
    omega⟩ : ∃ x, m < (x + 1) ^ 3)

private lemma icbrt_lt (m : ℕ) : m < (icbrt m + 1) ^ 3 :=
  Nat.find_spec (⟨m, by
    have h1 : (m + 1) ^ 3 = (m + 1) * ((m + 1) * (m + 1)) := by
      rw [Nat.pow_succ, Nat.pow_two, Nat.mul_comm]
    have h2 : m + 1 ≤ (m + 1) * ((m + 1) * (m + 1)) :=
      Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos m))
    omega⟩ : ∃ x, m < (x + 1) ^ 3)

private lemma icbrt_le (m : ℕ) : icbrt m ^ 3 ≤ m := by
  by_cases h0 : icbrt m = 0
  · rw [h0]; simp
  · have hlt : icbrt m - 1 < icbrt m := by omega
    have hnot := Nat.find_min (⟨m, by
      have h1 : (m + 1) ^ 3 = (m + 1) * ((m + 1) * (m + 1)) := by
        rw [Nat.pow_succ, Nat.pow_two, Nat.mul_comm]
      have h2 : m + 1 ≤ (m + 1) * ((m + 1) * (m + 1)) :=
        Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos m))
      omega⟩ : ∃ x, m < (x + 1) ^ 3) hlt
    have hsub : icbrt m - 1 + 1 = icbrt m := by omega
    rw [hsub] at hnot
    exact Nat.le_of_not_lt hnot

private noncomputable def Bfun (h : ℕ) : ℕ :=
  if h = 0 then 0
  else if h = 1 then 1
  else if h ≤ 512 then 32 * h
  else 64 * h - icbrt (192 ^ 3 * h ^ 2)

private lemma Bfun_le_64 (h : ℕ) (hh : 1 ≤ h) : Bfun h ≤ 64 * h - 63 := by
  unfold Bfun
  split_ifs with h0 h1 h512
  · omega
  · omega
  · omega
  · have hv : 63 ≤ icbrt (192 ^ 3 * h ^ 2) := by
      have hlt := icbrt_lt (192 ^ 3 * h ^ 2)
      have hbig : 63 ^ 3 < 192 ^ 3 * h ^ 2 := by
        have h1 : 513 ^ 2 ≤ h ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have h2 : 63 ^ 3 < 192 ^ 3 * 513 ^ 2 := by decide
        exact lt_of_lt_of_le h2 (Nat.mul_le_mul_left _ h1)
      by_contra hlt63
      have : (icbrt (192 ^ 3 * h ^ 2) + 1) ^ 3 ≤ 63 ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    omega

private lemma Bfun_strict_step (h : ℕ) (hh : 1 ≤ h) : Bfun h + 1 ≤ Bfun (h + 1) := by
  by_cases h511 : h ≤ 511
  · by_cases h1 : h = 1
    · subst h1
      have hB1 : Bfun 1 = 1 := by rw [Bfun, ite_eq_right (by omega), ite_eq_left rfl]
      have hB2 : Bfun 2 = 32 * 2 := by rw [Bfun, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [hB1, hB2]; omega
    · have hB1 : Bfun h = 32 * h := by rw [Bfun, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      have hB2 : Bfun (h + 1) = 32 * (h + 1) := by rw [Bfun, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [hB1, hB2]; omega
  by_cases h512 : h = 512
  · subst h512
    have hB1 : Bfun 512 = 32 * 512 := by rw [Bfun, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    have hB2 : Bfun 513 = 64 * 513 - icbrt (192 ^ 3 * 513 ^ 2) := by rw [Bfun, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hB1, hB2]
    have hv : icbrt (192 ^ 3 * 513 ^ 2) ≤ 12400 := by
      have hle := icbrt_le (192 ^ 3 * 513 ^ 2)
      by_contra hgt
      have h1 : 12401 ^ 3 ≤ icbrt (192 ^ 3 * 513 ^ 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have h2 : 192 ^ 3 * 513 ^ 2 < 12401 ^ 3 := by rw [Nat.pow_succ, Nat.pow_two, Nat.pow_two, Nat.pow_succ, Nat.pow_two]; omega
      exact absurd (lt_of_lt_of_le h2 (le_trans h1 hle)) (lt_irrefl _)
    omega
  · have hh513 : 513 ≤ h := by omega
    have hB1 : Bfun h = 64 * h - icbrt (192 ^ 3 * h ^ 2) := by rw [Bfun, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    have hB2 : Bfun (h + 1) = 64 * (h + 1) - icbrt (192 ^ 3 * (h + 1) ^ 2) := by rw [Bfun, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [hB1, hB2]
    let v := icbrt (192 ^ 3 * h ^ 2)
    let v' := icbrt (192 ^ 3 * (h + 1) ^ 2)
    have hv_lt : 192 ^ 3 * h ^ 2 < (v + 1) ^ 3 := icbrt_lt _
    have hv'_le : v' ^ 3 ≤ 192 ^ 3 * (h + 1) ^ 2 := icbrt_le _
    have hv_le32 : v' ≤ v + 32 := by
      by_contra hgt
      have hge : v + 33 ≤ v' := by omega
      have h3 : (v + 33) ^ 3 ≤ 192 ^ 3 * (h + 1) ^ 2 :=
        le_trans (Nat.pow_le_pow_left hge 3) hv'_le
      have hexp : (v + 1) ^ 3 + 96 * (v + 1) ^ 2 ≤ (v + 33) ^ 3 := by
        have h1 : v + 33 = (v + 1) + 32 := by omega
        rw [h1]; generalize v + 1 = x
        have hsq : (x + 32) ^ 2 = x ^ 2 + 64 * x + 1024 := by
          rw [Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        calc x ^ 3 + 96 * x ^ 2
            ≤ x ^ 3 + 96 * x ^ 2 + 3072 * x + 32768 := by omega
          _ = x ^ 2 * x + 64 * (x * x) + 1024 * x + (32 * x ^ 2 + 2048 * x + 32768) := by
              rw [← Nat.pow_succ x 2, ← Nat.pow_two x]; change x ^ 3 + 96 * x ^ 2 + 3072 * x + 32768 = x ^ 3 + 64 * x ^ 2 + 1024 * x + (32 * x ^ 2 + 2048 * x + 32768); omega
          _ = (x ^ 2 + 64 * x + 1024) * x + (x ^ 2 + 64 * x + 1024) * 32 := by
              rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 64 x x, Nat.add_mul, Nat.add_mul,
                Nat.mul_comm (x ^ 2) 32, Nat.mul_assoc 64 x 32, Nat.mul_comm x 32, ← Nat.mul_assoc 64 32 x]
          _ = (x + 32) ^ 2 * (x + 32) := by rw [← Nat.mul_add, ← hsq]
          _ = (x + 32) ^ 3 := (Nat.pow_succ (x + 32) 2).symm
      have hsq : 192 ^ 3 * (h + 1) ^ 2 = 192 ^ 3 * h ^ 2 + 192 ^ 3 * (2 * h + 1) := by
        have : (h + 1) ^ 2 = h ^ 2 + (2 * h + 1) := by
          rw [Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        rw [this, Nat.mul_add]
      have h96 : 192 ^ 3 * (2 * h + 1) ≤ 96 * (v + 1) ^ 2 := by
        by_contra hlt2
        have hle2 : 96 * (v + 1) ^ 2 ≤ 192 ^ 3 * (2 * h + 1) := by omega
        have hp3 := Nat.pow_le_pow_left hle2 3
        rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hp3
        have hv6 : (192 ^ 3 * h ^ 2) ^ 2 ≤ (v + 1) ^ 6 := by
          have := Nat.pow_le_pow_left (Nat.le_of_lt hv_lt) 2
          rw [← Nat.pow_mul] at this; exact this
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hv6
        have hL : 96 ^ 3 * (192 ^ 6 * h ^ 4) ≤ 192 ^ 9 * (2 * h + 1) ^ 3 :=
          le_trans (Nat.mul_le_mul_left _ hv6) hp3
        have h21 : 2 * h + 1 ≤ 3 * h := by omega
        have h21p : (2 * h + 1) ^ 3 ≤ (3 * h) ^ 3 := Nat.pow_le_pow_left h21 3
        rw [Nat.mul_pow] at h21p
        have hR : 96 ^ 3 * (192 ^ 6 * h ^ 4) ≤ 192 ^ 9 * (3 ^ 3 * h ^ 3) :=
          le_trans hL (Nat.mul_le_mul_left _ h21p)
        have hnum : 192 ^ 9 * 3 ^ 3 < 96 ^ 3 * 192 ^ 6 * 513 := by
          have h9 : (192 : ℕ) ^ 9 = 192 ^ 6 * 192 ^ 3 := by rw [← Nat.pow_add]
          have hsmall : 192 ^ 3 * 3 ^ 3 < 96 ^ 3 * 513 := by decide
          calc 192 ^ 9 * 3 ^ 3 = 192 ^ 6 * (192 ^ 3 * 3 ^ 3) := by rw [h9, Nat.mul_assoc]
            _ < 192 ^ 6 * (96 ^ 3 * 513) := Nat.mul_lt_mul_of_pos_left hsmall (Nat.pow_pos (by decide))
            _ = 96 ^ 3 * 192 ^ 6 * 513 := by ac_rfl
        have hhh : 96 ^ 3 * 192 ^ 6 * 513 * h ^ 3 ≤ 96 ^ 3 * (192 ^ 6 * h ^ 4) := by
          have : 513 * h ^ 3 ≤ h ^ 4 := by
            rw [Nat.pow_succ h 3, Nat.mul_comm (h ^ 3) h]
            exact Nat.mul_le_mul_right _ (by omega)
          calc 96 ^ 3 * 192 ^ 6 * 513 * h ^ 3
              = 96 ^ 3 * (192 ^ 6 * (513 * h ^ 3)) := by ac_rfl
            _ ≤ 96 ^ 3 * (192 ^ 6 * h ^ 4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)
        have hlt_all : 192 ^ 9 * (3 ^ 3 * h ^ 3) < 96 ^ 3 * 192 ^ 6 * 513 * h ^ 3 := by
          rw [← Nat.mul_assoc]
          exact Nat.mul_lt_mul_of_pos_right hnum (Nat.pow_pos (by omega))
        exact absurd (lt_of_le_of_lt (le_trans hhh hR) hlt_all) (lt_irrefl _)
      omega
    have hv_le24 : v ≤ 24 * h := by
      have hv3 := icbrt_le (192 ^ 3 * h ^ 2)
      by_contra hgt
      have h1 : (24 * h) ^ 3 < v ^ 3 := Nat.pow_lt_pow_left (by omega) (by decide)
      rw [Nat.mul_pow] at h1
      have h2 : 192 ^ 3 * h ^ 2 < 24 ^ 3 * h ^ 3 := by
        rw [Nat.pow_succ h 2, Nat.mul_comm (h ^ 2) h, ← Nat.mul_assoc]
        have : 192 ^ 3 < 24 ^ 3 * h := by
          have : 192 ^ 3 = 24 ^ 3 * 512 := by decide
          rw [this]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
        exact Nat.mul_lt_mul_of_pos_right this (Nat.pow_pos (by omega))
      exact absurd (lt_trans (lt_of_le_of_lt hv3 h2) h1) (lt_irrefl _)
    change 64 * h - v + 1 ≤ 64 * (h + 1) - v'
    omega

private lemma Bfun_split_ge {h s : ℕ} (hh : 513 ≤ h) (hs_lo : 8 * s ^ 3 ≤ Bfun h) :
    Bfun ((h + 1) / 2) ≤ Bfun h / 2 - 4 * (s + 1) ^ 2 := by
  let v := icbrt (192 ^ 3 * h ^ 2)
  have hBh : Bfun h = 64 * h - v := by
    unfold Bfun; split_ifs <;> omega
  have hv_lt : 192 ^ 3 * h ^ 2 < (v + 1) ^ 3 := icbrt_lt _
  have hv_le : v ^ 3 ≤ 192 ^ 3 * h ^ 2 := icbrt_le _
  have hv_le24 : v ≤ 24 * h := by
    by_contra hgt
    have h1 : (24 * h) ^ 3 < v ^ 3 := Nat.pow_lt_pow_left (by omega) (by decide)
    rw [Nat.mul_pow] at h1
    have h2 : 192 ^ 3 * h ^ 2 < 24 ^ 3 * h ^ 3 := by
      rw [Nat.pow_succ h 2, Nat.mul_comm (h ^ 2) h, ← Nat.mul_assoc]
      have : 192 ^ 3 < 24 ^ 3 * h := by
        have : 192 ^ 3 = 24 ^ 3 * 512 := by decide
        rw [this]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
      exact Nat.mul_lt_mul_of_pos_right this (Nat.pow_pos (by omega))
    omega
  have hs3_le : s ^ 3 ≤ 8 * h := by omega
  have h48s2 : 48 * s ^ 2 ≤ v := by
    by_contra hgt
    have hge : v + 1 ≤ 48 * s ^ 2 := by omega
    have hp3 := Nat.pow_le_pow_left hge 3
    rw [Nat.mul_pow, ← Nat.pow_mul] at hp3
    have hs6 : s ^ 6 ≤ 64 * h ^ 2 := by
      have := Nat.pow_le_pow_left hs3_le 2
      rw [← Nat.pow_mul, Nat.mul_pow] at this; exact this
    have hnum : 48 ^ 3 * 64 = 192 ^ 3 := by decide
    have hbad : (v + 1) ^ 3 ≤ 192 ^ 3 * h ^ 2 := by
      calc (v + 1) ^ 3 ≤ 48 ^ 3 * s ^ 6 := hp3
        _ ≤ 48 ^ 3 * (64 * h ^ 2) := Nat.mul_le_mul_left _ hs6
        _ = 192 ^ 3 * h ^ 2 := by rw [← Nat.mul_assoc, hnum]
    omega
  let h' := (h + 1) / 2
  by_cases hh' : h' ≤ 512
  · have hBh' : Bfun h' = 32 * h' := by
      unfold Bfun; split_ifs <;> omega
    have hs_le20 : s ≤ 20 := by
      by_contra hgt
      have : 21 ^ 3 ≤ s ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have : 8 * 1024 < 21 ^ 3 := by decide
      omega
    have h4s : 4 * (s + 1) ^ 2 ≤ 4 * 21 ^ 2 :=
      Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2)
    have h21 : 4 * 21 ^ 2 = 1764 := by decide
    rw [hBh, hBh']
    omega
  · have hh1025 : 1025 ≤ h := by omega
    let v' := icbrt (192 ^ 3 * h' ^ 2)
    have hBh' : Bfun h' = 64 * h' - v' := by
      unfold Bfun; split_ifs <;> omega
    have hv'_lt : 192 ^ 3 * h' ^ 2 < (v' + 1) ^ 3 := icbrt_lt _
    have h8v' : 5 * v ≤ 8 * v' + 7 := by
      by_contra hgt
      have hle : 8 * (v' + 1) ≤ 5 * v := by omega
      have hp3 := Nat.pow_le_pow_left hle 3
      rw [Nat.mul_pow, Nat.mul_pow] at hp3
      have h4h : h ^ 2 ≤ 4 * h' ^ 2 := by
        have h2h : h ≤ 2 * h' := by omega
        have := Nat.pow_le_pow_left h2h 2
        rw [Nat.mul_pow] at this; exact this
      have h512 : 8 ^ 3 = 128 * 4 := by decide
      have h125 : 5 ^ 3 = 125 := by decide
      have hbig : 128 * v ^ 3 < 8 ^ 3 * (v' + 1) ^ 3 := by
        calc 128 * v ^ 3 ≤ 128 * (192 ^ 3 * h ^ 2) := Nat.mul_le_mul_left _ hv_le
          _ ≤ 128 * (192 ^ 3 * (4 * h' ^ 2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h4h)
          _ = 128 * 4 * (192 ^ 3 * h' ^ 2) := by ac_rfl
          _ < 128 * 4 * (v' + 1) ^ 3 := Nat.mul_lt_mul_of_pos_left hv'_lt (by decide)
          _ = 8 ^ 3 * (v' + 1) ^ 3 := by rw [h512]
      omega
    have hv_ge : 19392 ≤ v := by
      by_contra hlt
      have : (v + 1) ^ 3 ≤ 19392 ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have h1 : 19392 ^ 3 < 192 ^ 3 * 1025 ^ 2 := by rw [Nat.pow_succ, Nat.pow_two, Nat.pow_succ, Nat.pow_two, Nat.pow_two]; omega
      have h2 : 192 ^ 3 * 1025 ^ 2 ≤ 192 ^ 3 * h ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh1025 2)
      omega
    have h192s : 192 * s + 909 ≤ v := by
      by_contra hgt
      have h1 : v - 909 < 192 * s := by omega
      have h2 := Nat.pow_lt_pow_left h1 (by decide : 2 ≠ 0)
      rw [Nat.mul_pow] at h2
      have h3 : 192 ^ 2 * s ^ 2 = 768 * (48 * s ^ 2) := by
        have : 192 ^ 2 = 768 * 48 := by decide
        rw [this, Nat.mul_assoc]
      have h4 : 768 * v ≤ (v - 909) ^ 2 := by
        rw [Nat.pow_two]
        have hsub : 18483 ≤ v - 909 := by omega
        have hmul : 18483 * (v - 909) ≤ (v - 909) * (v - 909) :=
          Nat.mul_le_mul_right _ hsub
        omega
      have h5 : 192 ^ 2 * s ^ 2 ≤ 768 * v := by
        rw [h3]; exact Nat.mul_le_mul_left 768 h48s2
      omega
    have h4s : 4 * (s + 1) ^ 2 = 4 * s ^ 2 + 8 * s + 4 := by
      rw [Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    rw [hBh, hBh', h4s]
    omega

private lemma vdisj_Bfun (h : ℕ) :
    ∀ n, 0 < n → ∀ (A : Fin n → Fin n → Prop) [DecidableRel A],
      (∀ v, Bfun h ≤ (Finset.univ.filter (A v)).card) → PacksVDisj A h := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    intro n hn A _ hdeg
    by_cases h0 : h = 0
    · subst h0
      exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    by_cases h1 : h = 1
    · subst h1
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      have hB1 : Bfun 1 = 1 := by unfold Bfun; simp
      exact has_one_cycle A (fun v => by have hv := hdeg v; rw [hB1] at hv; exact hv)
    let k := h - 1
    have hk1 : 1 ≤ k := by omega
    have hh_eq : k + 1 = h := by omega
    rw [← hh_eq]
    by_contra hno
    have hce : HasCE k (Bfun h) :=
      ⟨n, hn, A, fun v => by convert hdeg v, hno⟩
    have hih_prev : ∀ m, 0 < m → ∀ (B : Fin m → Fin m → Prop) [DecidableRel B],
        (∀ v, Bfun h - 1 ≤ (Finset.univ.filter (B v)).card) → PacksVDisj B k := by
      intro m hm B _ hBdeg
      have hstep := Bfun_strict_step k hk1
      rw [hh_eq] at hstep
      exact ih k (by omega) m hm B (fun v => le_trans (by omega : Bfun k ≤ Bfun h - 1) (hBdeg v))
    by_cases h512 : h ≤ 512
    · have hBh : Bfun h = 32 * (k + 1) := by
        rw [Bfun, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h512, hh_eq]
      rw [hBh] at hce hih_prev
      exact no_ce_small hk1 (by omega) hih_prev hce
    · have hh513 : 513 ≤ h := by omega
      let r := Bfun h
      let s := icbrt (r / 8)
      have hr_ge : 32 * h ≤ r := by
        have hBh : r = 64 * h - icbrt (192 ^ 3 * h ^ 2) := by
          rw [show r = Bfun h from rfl, Bfun, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        have hv_le24 : icbrt (192 ^ 3 * h ^ 2) ≤ 24 * h := by
          have hv3 := icbrt_le (192 ^ 3 * h ^ 2)
          by_contra hgt
          have h1 : (24 * h) ^ 3 < icbrt (192 ^ 3 * h ^ 2) ^ 3 :=
            Nat.pow_lt_pow_left (by omega) (by decide)
          rw [Nat.mul_pow] at h1
          have h2 : 192 ^ 3 * h ^ 2 < 24 ^ 3 * h ^ 3 := by
            rw [Nat.pow_succ h 2, Nat.mul_comm (h ^ 2) h, ← Nat.mul_assoc]
            have : 192 ^ 3 < 24 ^ 3 * h := by
              have : 192 ^ 3 = 24 ^ 3 * 512 := by decide
              rw [this]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
            exact Nat.mul_lt_mul_of_pos_right this (Nat.pow_pos (by omega))
          omega
        omega
      have hs_lo : 8 * s ^ 3 ≤ r := by
        have := icbrt_le (r / 8)
        dsimp only [s]; omega
      have hs_hi : r < 8 * (s + 1) ^ 3 := by
        have := icbrt_lt (r / 8)
        dsimp only [s]; omega
      have hs8 : 8 ≤ s := by
        by_contra hlt8
        have : (s + 1) ^ 3 ≤ 8 ^ 3 := Nat.pow_le_pow_left (by omega) 3
        have : 8 * 8 ^ 3 = 4096 := by decide
        omega
      have hkr : k ≤ r := by omega
      have hih_split : ∀ m, 0 < m → ∀ (B : Fin m → Fin m → Prop) [DecidableRel B],
          (∀ v, r / 2 - 4 * (s + 1) ^ 2 ≤ (Finset.univ.filter (B v)).card) →
          PacksVDisj B ((k + 2) / 2) := by
        intro m hm B _ hBdeg
        have hkeq : (k + 2) / 2 = (h + 1) / 2 := by omega
        rw [hkeq]
        have hsplit := Bfun_split_ge hh513 hs_lo
        exact ih ((h + 1) / 2) (by omega) m hm B (fun v => le_trans hsplit (hBdeg v))
      exact split_large_ce hk1 hs8 hs_lo hs_hi hkr hih_prev hih_split hce

theorem wishpool_solution : wishpool_target_prop := by
  apply vdisj_to_main_theorem
  intro V _ hne A _ h hh hdeg
  classical
  obtain ⟨f, hfinj, _⟩ := finset_inj_fin (Finset.univ : Finset V)
  have hcard : (Finset.univ : Finset V).card = Fintype.card V := Finset.card_univ
  have hf_surj : Function.Surjective f := by
    have himg : (Finset.univ : Finset (Fin (Finset.univ : Finset V).card)).image f = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_image_of_injective _ hfinj, show (Finset.univ : Finset (Fin (Finset.univ : Finset V).card)).card = (Finset.univ : Finset V).card from by rw [Finset.card_univ, Fintype.card_fin]]
    intro v
    have hv : v ∈ (Finset.univ : Finset (Fin (Finset.univ : Finset V).card)).image f := by
      rw [himg]; exact Finset.mem_univ v
    rcases Finset.mem_image.mp hv with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  let e : Fin (Finset.univ : Finset V).card ≃ V := Equiv.ofBijective f ⟨hfinj, hf_surj⟩
  have hpos : 0 < (Finset.univ : Finset V).card := by
    rw [hcard]; exact Fintype.card_pos_iff.mpr hne
  let B : Fin (Finset.univ : Finset V).card → Fin (Finset.univ : Finset V).card → Prop :=
    fun i j => A (e i) (e j)
  have hBdeg : ∀ i, Bfun h ≤ (Finset.univ.filter (B i)).card := by
    intro i
    have hcard_eq : (Finset.univ.filter (B i)).card = (Finset.univ.filter (A (e i))).card := by
      rw [← Finset.card_image_of_injective (Finset.univ.filter (B i)) e.injective]
      congr 1; ext w
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, B]
      exact ⟨fun ⟨j, hj, hjw⟩ => hjw ▸ hj, fun hw => ⟨e.symm w, by rw [e.apply_symm_apply]; exact hw, e.apply_symm_apply w⟩⟩
    rw [hcard_eq]
    exact le_trans (Bfun_le_64 h hh) (hdeg (e i))
  exact packsVDisj_equiv e (fun _ _ h => h) (vdisj_Bfun h _ hpos B hBdeg)
