import Target
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.IntervalCases

def pinOrient (a b q : Point29) : ℝ :=
  (b.1 - a.1) * (q.2 - a.2) - (b.2 - a.2) * (q.1 - a.1)

theorem pinOrient_cycle (a b c : Point29) : pinOrient a b c = pinOrient b c a := by
  unfold pinOrient
  ring

theorem pinOrient_convex {a b u v : Point29} {r s : ℝ} (hrs : r + s = 1) :
    pinOrient a b (r • u + s • v) = r * pinOrient a b u + s * pinOrient a b v := by
  simp [pinOrient, Prod.smul_fst, Prod.smul_snd]
  linear_combination (a.2 * b.1 - a.1 * b.2) * hrs

theorem pinOrient_nonneg_convex (a b : Point29) :
    Convex ℝ {q | 0 ≤ pinOrient a b q} := by
  intro u hu v hv r s hr hs hrs
  change 0 ≤ pinOrient a b (r • u + s • v)
  rw [pinOrient_convex hrs]
  exact add_nonneg (mul_nonneg hr hu) (mul_nonneg hs hv)

theorem pinTriangle_mem_iff {a b c q : Point29} (h : 0 < pinOrient a b c) :
    q ∈ convexHull ℝ ({a, b, c} : Set Point29) ↔
      0 ≤ pinOrient a b q ∧ 0 ≤ pinOrient b c q ∧ 0 ≤ pinOrient c a q := by
  constructor
  · intro hq
    have ha (u v w : Point29) (huw : 0 ≤ pinOrient u v w) :
        convexHull ℝ ({u, v, w} : Set Point29) ⊆ {x | 0 ≤ pinOrient u v x} := by
      apply convexHull_min _ (pinOrient_nonneg_convex _ _)
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · simp [pinOrient, mul_comm]
      · simp [pinOrient, mul_comm]
      · exact huw
    refine ⟨ha a b c h.le hq, ?_, ?_⟩
    · have hb : ({a, b, c} : Set Point29) = {b, c, a} := by
        ext x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rw [hb] at hq
      exact ha b c a ((pinOrient_cycle a b c) ▸ h.le) hq
    · have hb : ({a, b, c} : Set Point29) = {c, a, b} := by
        ext x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rw [hb] at hq
      exact ha c a b ((pinOrient_cycle b c a) ▸ ((pinOrient_cycle a b c) ▸ h.le)) hq
  · rintro ⟨hq₁, hq₂, hq₃⟩
    let D := pinOrient a b c
    let w : Fin 3 → ℝ := ![pinOrient b c q / D, pinOrient c a q / D, pinOrient a b q / D]
    refine mem_convexHull_of_exists_fintype w ![a, b, c] ?_ ?_ ?_ ?_
    · intro i
      fin_cases i <;> simp [w, div_nonneg, h.le, hq₁, hq₂, hq₃, D]
    · simp [Fin.sum_univ_succ, w, D]
      field_simp
      unfold pinOrient
      ring
    · intro i
      fin_cases i <;> simp
    · apply Prod.ext
      · simp [Fin.sum_univ_succ, w, D]
        field_simp
        unfold pinOrient
        ring
      · simp [Fin.sum_univ_succ, w, D]
        field_simp
        unfold pinOrient
        ring

def pinVertex : ℕ → Point29
  | 0 => (0, 0)
  | 1 => (-1, -1)
  | 2 => (2, 0)
  | 3 => (4, -1)
  | 4 => (0, 2)
  | 5 => (-1, 4)
  | _ => (0, 0)

def pinFace (i j k : ℕ) : Set Point29 := {pinVertex i, pinVertex j, pinVertex k}

def pinRegion : Set Point29 :=
  convexHull ℝ (pinFace 0 1 2) ∪ convexHull ℝ (pinFace 2 3 4) ∪
    convexHull ℝ (pinFace 4 5 0) ∪ convexHull ℝ (pinFace 0 2 4)

theorem pin_first_ear {q : Point29} : q ∈ convexHull ℝ (pinFace 0 1 2) ↔
    q.2 ≤ 0 ∧ q.2 ≤ q.1 ∧ q.1 ≤ 3 * q.2 + 2 := by
  unfold pinFace
  rw [pinTriangle_mem_iff (by norm_num [pinVertex, pinOrient])]
  simp [pinVertex, pinOrient]
  constructor <;> intro h <;> obtain ⟨h₁, h₂, h₃⟩ := h <;>
    exact ⟨by linarith, by linarith, by linarith⟩

theorem pin_second_ear {q : Point29} : q ∈ convexHull ℝ (pinFace 2 3 4) ↔
    2 ≤ q.1 + q.2 ∧ 2 ≤ q.1 + 2 * q.2 ∧ 3 * q.1 + 4 * q.2 ≤ 8 := by
  unfold pinFace
  rw [pinTriangle_mem_iff (by norm_num [pinVertex, pinOrient])]
  simp [pinVertex, pinOrient]
  constructor <;> intro h <;> obtain ⟨h₁, h₂, h₃⟩ := h <;>
    exact ⟨by linarith, by linarith, by linarith⟩

theorem pin_third_ear {q : Point29} : q ∈ convexHull ℝ (pinFace 4 5 0) ↔
    q.1 ≤ 0 ∧ 0 ≤ q.2 + 4 * q.1 ∧ q.2 + 2 * q.1 ≤ 2 := by
  unfold pinFace
  rw [pinTriangle_mem_iff (by norm_num [pinVertex, pinOrient])]
  simp [pinVertex, pinOrient]
  constructor <;> intro h <;> obtain ⟨h₁, h₂, h₃⟩ := h <;>
    exact ⟨by linarith, by linarith, by linarith⟩

theorem pin_center {q : Point29} : q ∈ convexHull ℝ (pinFace 0 2 4) ↔
    0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 2 := by
  unfold pinFace
  rw [pinTriangle_mem_iff (by norm_num [pinVertex, pinOrient])]
  simp [pinVertex, pinOrient]
  constructor <;> intro h <;> obtain ⟨h₁, h₂, h₃⟩ := h <;>
    exact ⟨by linarith, by linarith, by linarith⟩

theorem pinRegion_compact : IsCompact pinRegion := by
  have hc (i j k : ℕ) : IsCompact (convexHull ℝ (pinFace i j k)) := by
    unfold pinFace
    exact (Set.toFinite _).isCompact_convexHull ℝ
  exact (((hc 0 1 2).union (hc 2 3 4)).union (hc 4 5 0)).union (hc 0 2 4)

theorem pinRegion_mem_iff {q : Point29} : q ∈ pinRegion ↔
    ((q.2 ≤ 0 ∧ q.2 ≤ q.1 ∧ q.1 ≤ 3 * q.2 + 2) ∨
      (2 ≤ q.1 + q.2 ∧ 2 ≤ q.1 + 2 * q.2 ∧ 3 * q.1 + 4 * q.2 ≤ 8)) ∨
      (q.1 ≤ 0 ∧ 0 ≤ q.2 + 4 * q.1 ∧ q.2 + 2 * q.1 ≤ 2) ∨
      (0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 2) := by
  simp only [pinRegion, Set.mem_union, pin_first_ear, pin_second_ear, pin_third_ear, pin_center]
  tauto

noncomputable def pinMid (u v : Point29) : Point29 := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v

theorem pin_forbidden_midpoints :
    pinMid (pinVertex 0) (pinVertex 3) ∉ pinRegion ∧
    pinMid (pinVertex 1) (pinVertex 3) ∉ pinRegion ∧
    pinMid (pinVertex 1) (pinVertex 4) ∉ pinRegion ∧
    pinMid (pinVertex 1) (pinVertex 5) ∉ pinRegion ∧
    pinMid (pinVertex 2) (pinVertex 5) ∉ pinRegion ∧
    pinMid (pinVertex 3) (pinVertex 5) ∉ pinRegion := by
  norm_num [pinRegion_mem_iff, pinMid, pinVertex, Prod.smul_fst, Prod.smul_snd]

def pinAllowed (T : Set Point29) : Prop :=
  T = pinFace 0 1 2 ∨ T = pinFace 2 3 4 ∨ T = pinFace 4 5 0 ∨ T = pinFace 0 2 4

theorem pin_classify_indexed_face {i j k : ℕ} (hij : i < j) (hjk : j < k)
    (hkn : k < 6) (hsub : convexHull ℝ (pinFace i j k) ⊆ pinRegion) :
    pinAllowed (pinFace i j k) := by
  have hmid (u v : Point29) (hu : u ∈ pinFace i j k) (hv : v ∈ pinFace i j k) :
      pinMid u v ∈ pinRegion :=
    hsub (convex_convexHull ℝ _ (subset_convexHull ℝ _ hu) (subset_convexHull ℝ _ hv)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1))
  have forbidden := pin_forbidden_midpoints
  have hi : i < 6 := by omega
  have hj : j < 6 := by omega
  interval_cases i <;> interval_cases j <;> interval_cases k <;> try omega
  · exact Or.inl rfl
  · exact (forbidden.1 (hmid (pinVertex 0) (pinVertex 3) (by simp [pinFace]) (by simp [pinFace]))).elim
  · exact (forbidden.2.2.1 (hmid (pinVertex 1) (pinVertex 4) (by simp [pinFace]) (by simp [pinFace]))).elim
  · exact (forbidden.2.2.2.1 (hmid (pinVertex 1) (pinVertex 5) (by simp [pinFace]) (by simp [pinFace]))).elim
  · exact (forbidden.1 (hmid (pinVertex 0) (pinVertex 3) (by simp [pinFace]) (by simp [pinFace]))).elim
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact (forbidden.2.2.2.2.1 (hmid (pinVertex 2) (pinVertex 5) (by simp [pinFace]) (by simp [pinFace]))).elim
  · exact (forbidden.1 (hmid (pinVertex 0) (pinVertex 3) (by simp [pinFace]) (by simp [pinFace]))).elim
  · exact (forbidden.1 (hmid (pinVertex 0) (pinVertex 3) (by simp [pinFace]) (by simp [pinFace]))).elim
  · refine Or.inr (Or.inr (Or.inl ?_))
    unfold pinFace
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · exact (forbidden.2.1 (hmid (pinVertex 1) (pinVertex 3) (by simp [pinFace]) (by simp [pinFace]))).elim
  · exact (forbidden.2.2.1 (hmid (pinVertex 1) (pinVertex 4) (by simp [pinFace]) (by simp [pinFace]))).elim
  · exact (forbidden.2.2.2.1 (hmid (pinVertex 1) (pinVertex 5) (by simp [pinFace]) (by simp [pinFace]))).elim
  · exact (forbidden.2.1 (hmid (pinVertex 1) (pinVertex 3) (by simp [pinFace]) (by simp [pinFace]))).elim
  · exact (forbidden.2.1 (hmid (pinVertex 1) (pinVertex 3) (by simp [pinFace]) (by simp [pinFace]))).elim
  · exact (forbidden.2.2.1 (hmid (pinVertex 1) (pinVertex 4) (by simp [pinFace]) (by simp [pinFace]))).elim
  · exact Or.inr (Or.inl rfl)
  · exact (forbidden.2.2.2.2.1 (hmid (pinVertex 2) (pinVertex 5) (by simp [pinFace]) (by simp [pinFace]))).elim
  · exact (forbidden.2.2.2.2.1 (hmid (pinVertex 2) (pinVertex 5) (by simp [pinFace]) (by simp [pinFace]))).elim
  · exact (forbidden.2.2.2.2.2 (hmid (pinVertex 3) (pinVertex 5) (by simp [pinFace]) (by simp [pinFace]))).elim

theorem pin_classify_face {T : Set Point29}
    (hverts : T ⊆ {x | ∃ j < 6, x = pinVertex j})
    (hcard : T.ncard = 3) (hsub : convexHull ℝ T ⊆ pinRegion) :
    pinAllowed T := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Set.ncard_eq_three.mp hcard
  obtain ⟨i, hin, rfl⟩ := hverts (Set.mem_insert _ _)
  obtain ⟨j, hjn, rfl⟩ := hverts (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  obtain ⟨k, hkn, rfl⟩ := hverts (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hij : i ≠ j := fun h => hab (congrArg pinVertex h)
  have hik : i ≠ k := fun h => hac (congrArg pinVertex h)
  have hjk : j ≠ k := fun h => hbc (congrArg pinVertex h)
  have sorted (x y z : ℕ) (hxy : x < y) (hyz : y < z) (hzn : z < 6)
      (heq : pinFace x y z = pinFace i j k) : pinAllowed (pinFace i j k) :=
    heq ▸ pin_classify_indexed_face hxy hyz hzn (heq.symm ▸ hsub)
  have swapLast (a b c : ℕ) : pinFace a b c = pinFace a c b := by
    ext x
    simp only [pinFace, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have swapFirst (a b c : ℕ) : pinFace a b c = pinFace b a c := by
    ext x
    simp only [pinFace, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rcases lt_or_gt_of_ne hij with hij' | hji'
  · rcases lt_or_gt_of_ne hjk with hjk' | hkj'
    · exact sorted i j k hij' hjk' hkn rfl
    · rcases lt_or_gt_of_ne hik with hik' | hki'
      · exact sorted i k j hik' hkj' hjn (swapLast i k j)
      · exact sorted k i j hki' hij' hjn ((swapFirst k i j).trans (swapLast i k j))
  · rcases lt_or_gt_of_ne hik with hik' | hki'
    · exact sorted j i k hji' hik' hkn (swapFirst j i k)
    · rcases lt_or_gt_of_ne hjk with hjk' | hkj'
      · exact sorted j k i hjk' hki' hin ((swapLast j k i).trans (swapFirst j i k))
      · exact sorted k j i hkj' hji' hin
          ((swapLast k j i).trans ((swapFirst k i j).trans (swapLast i k j)))

def pinFaceAt : Fin 4 → Set Point29 :=
  ![pinFace 0 1 2, pinFace 2 3 4, pinFace 4 5 0, pinFace 0 2 4]

noncomputable def pinWitness : Fin 4 → Point29 :=
  ![(1 / 3, -1 / 3), (2, 1 / 3), (-1 / 3, 2), (2 / 3, 2 / 3)]

theorem pin_witness_mem_iff (i j : Fin 4) :
    pinWitness i ∈ convexHull ℝ (pinFaceAt j) ↔ i = j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [pinWitness, pinFaceAt, pin_first_ear, pin_second_ear, pin_third_ear, pin_center]

theorem pinFaceAt_injective : Function.Injective pinFaceAt := by
  intro i j heq
  have h := (pin_witness_mem_iff i i).2 rfl
  rw [heq] at h
  exact (pin_witness_mem_iff i j).1 h

theorem pin_allowed_has_index {T : Set Point29} (h : pinAllowed T) :
    ∃ i : Fin 4, T = pinFaceAt i := by
  rcases h with h | h | h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩
  · exact ⟨2, h⟩
  · exact ⟨3, h⟩

theorem pinVertex_injOn : Set.InjOn pinVertex {i | i < 6} := by
  intro i hi j hj h
  change i < 6 at hi
  change j < 6 at hj
  interval_cases i <;> interval_cases j <;> first | rfl | (norm_num [pinVertex] at h)

theorem pin_ears_inter (i j : Fin 4) (hi : i < 3) (hj : j < 3) (hne : i ≠ j) :
    ((pinFaceAt i) ∩ (pinFaceAt j)).ncard = 1 := by
  have h01 : pinFaceAt 0 ∩ pinFaceAt 1 = {pinVertex 2} := by
    have h0 : pinVertex 0 ≠ pinVertex 2 := by norm_num [pinVertex]
    have h1 : pinVertex 0 ≠ pinVertex 3 := by norm_num [pinVertex]
    have h2 : pinVertex 0 ≠ pinVertex 4 := by norm_num [pinVertex]
    have h3 : pinVertex 1 ≠ pinVertex 2 := by norm_num [pinVertex]
    have h4 : pinVertex 1 ≠ pinVertex 3 := by norm_num [pinVertex]
    have h5 : pinVertex 1 ≠ pinVertex 4 := by norm_num [pinVertex]
    ext x
    change x ∈ pinFace 0 1 2 ∩ pinFace 2 3 4 ↔ x ∈ {pinVertex 2}
    simp only [pinFace, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    grind
  have h02 : pinFaceAt 0 ∩ pinFaceAt 2 = {pinVertex 0} := by
    have h0 : pinVertex 1 ≠ pinVertex 4 := by norm_num [pinVertex]
    have h1 : pinVertex 1 ≠ pinVertex 5 := by norm_num [pinVertex]
    have h2 : pinVertex 1 ≠ pinVertex 0 := by norm_num [pinVertex]
    have h3 : pinVertex 2 ≠ pinVertex 4 := by norm_num [pinVertex]
    have h4 : pinVertex 2 ≠ pinVertex 5 := by norm_num [pinVertex]
    have h5 : pinVertex 2 ≠ pinVertex 0 := by norm_num [pinVertex]
    ext x
    change x ∈ pinFace 0 1 2 ∩ pinFace 4 5 0 ↔ x ∈ {pinVertex 0}
    simp only [pinFace, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    grind
  have h12 : pinFaceAt 1 ∩ pinFaceAt 2 = {pinVertex 4} := by
    have h0 : pinVertex 2 ≠ pinVertex 4 := by norm_num [pinVertex]
    have h1 : pinVertex 2 ≠ pinVertex 5 := by norm_num [pinVertex]
    have h2 : pinVertex 2 ≠ pinVertex 0 := by norm_num [pinVertex]
    have h3 : pinVertex 3 ≠ pinVertex 4 := by norm_num [pinVertex]
    have h4 : pinVertex 3 ≠ pinVertex 5 := by norm_num [pinVertex]
    have h5 : pinVertex 3 ≠ pinVertex 0 := by norm_num [pinVertex]
    ext x
    change x ∈ pinFace 2 3 4 ∩ pinFace 4 5 0 ↔ x ∈ {pinVertex 4}
    simp only [pinFace, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    grind
  have hcases : ∀ k : Fin 4, k < 3 → k = 0 ∨ k = 1 ∨ k = 2 := by decide
  have hi' := hcases i hi
  have hj' := hcases j hj
  rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl
  all_goals
    first
    | exact (hne rfl).elim
    | rw [h01, Set.ncard_singleton]
    | rw [h02, Set.ncard_singleton]
    | rw [h12, Set.ncard_singleton]
    | rw [Set.inter_comm, h01, Set.ncard_singleton]
    | rw [Set.inter_comm, h02, Set.ncard_singleton]
    | rw [Set.inter_comm, h12, Set.ncard_singleton]

theorem pin_no_hamiltonian_path : ¬ path29 6 pinVertex pinRegion := by
  intro h
  obtain ⟨m, T, _, hfaces, _, hcover, hdistinct, hadj⟩ := h
  have hc (i : ℕ) (hi : i < m) : ∃ j : Fin 4, T i = pinFaceAt j := by
    apply pin_allowed_has_index
    exact pin_classify_face (hfaces i hi).1 (hfaces i hi).2.1
      (fun x hx => (hcover x).2 ⟨i, hi, hx⟩)
  have hreach (j : Fin 4) : ∃ i : Fin m, T i.val = pinFaceAt j := by
    have hW : pinWitness j ∈ pinRegion := by
      fin_cases j <;> norm_num [pinWitness, pinRegion_mem_iff]
    obtain ⟨i, hi, hw⟩ := (hcover (pinWitness j)).1 hW
    obtain ⟨k, hk⟩ := hc i hi
    rw [hk] at hw
    have heq := (pin_witness_mem_iff j k).1 hw
    exact ⟨⟨i, hi⟩, heq ▸ hk⟩
  choose i hi using hreach
  have h_inj : Function.Injective i := by
    intro a b heq
    apply pinFaceAt_injective
    exact (hi a).symm.trans (heq ▸ hi b)
  have hm : 4 ≤ m := by
    simpa using Fintype.card_le_of_injective i h_inj
  have hcentral (i : ℕ) (hi : i + 1 < m) : T i = pinFaceAt 3 ∨ T (i + 1) = pinFaceAt 3 := by
    obtain ⟨a, ha⟩ := hc i (by omega)
    obtain ⟨b, hb⟩ := hc (i + 1) hi
    by_cases ha3 : a = 3
    · exact Or.inl (ha3 ▸ ha)
    by_cases hb3 : b = 3
    · exact Or.inr (hb3 ▸ hb)
    have hlt (j : Fin 4) (hj : j ≠ 3) : j < 3 := by
      exact (show ∀ k : Fin 4, k ≠ 3 → k < 3 by decide) j hj
    have hne : a ≠ b := by
      intro heq
      exact (hdistinct i (by omega) (i + 1) hi (by omega)).1 (ha.trans (heq ▸ hb).symm)
    have hpair := hadj i hi
    rw [ha, hb, pin_ears_inter _ _ (hlt a ha3) (hlt b hb3) hne] at hpair
    omega
  obtain hc0 | hc1 := hcentral 0 (by omega)
  · obtain hc2 | hc3 := hcentral 2 (by omega)
    · exact (hdistinct 0 (by omega) 2 (by omega) (by omega)).1 (hc0.trans hc2.symm)
    · exact (hdistinct 0 (by omega) 3 (by omega) (by omega)).1 (hc0.trans hc3.symm)
  · obtain hc2 | hc3 := hcentral 2 (by omega)
    · exact (hdistinct 1 (by omega) 2 (by omega) (by omega)).1 (hc1.trans hc2.symm)
    · exact (hdistinct 1 (by omega) 3 (by omega) (by omega)).1 (hc1.trans hc3.symm)

noncomputable def pinRotate : Point29 ≃ₜ Point29 where
  toFun q := (2 - q.1 - q.2, q.1)
  invFun q := (q.2, 2 - q.1 - q.2)
  left_inv := by
    intro q
    apply Prod.ext
    · rfl
    · change 2 - (2 - q.1 - q.2) - q.1 = q.2
      ring
  right_inv := by
    intro q
    apply Prod.ext
    · change 2 - q.2 - (2 - q.1 - q.2) = q.1
      ring
    · rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem pinRotate_region (q : Point29) : pinRotate q ∈ pinRegion ↔ q ∈ pinRegion := by
  rw [pinRegion_mem_iff, pinRegion_mem_iff]
  change
    (((q.1 ≤ 0 ∧ q.1 ≤ 2 - q.1 - q.2 ∧ 2 - q.1 - q.2 ≤ 3 * q.1 + 2) ∨
      (2 ≤ (2 - q.1 - q.2) + q.1 ∧ 2 ≤ (2 - q.1 - q.2) + 2 * q.1 ∧
        3 * (2 - q.1 - q.2) + 4 * q.1 ≤ 8)) ∨
      ((2 - q.1 - q.2) ≤ 0 ∧ 0 ≤ q.1 + 4 * (2 - q.1 - q.2) ∧
        q.1 + 2 * (2 - q.1 - q.2) ≤ 2) ∨
      (0 ≤ 2 - q.1 - q.2 ∧ 0 ≤ q.1 ∧ (2 - q.1 - q.2) + q.1 ≤ 2)) ↔ _
  constructor
  · rintro ((h | h) | h | h)
    · exact Or.inr (Or.inl ⟨by linarith [h.1], by linarith [h.2.2], by linarith [h.2.1]⟩)
    · exact Or.inl (Or.inl ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩)
    · exact Or.inl (Or.inr ⟨by linarith [h.1], by linarith [h.2.2], by linarith [h.2.1]⟩)
    · exact Or.inr (Or.inr ⟨by linarith [h.2.1], by linarith [h.2.2], by linarith [h.1]⟩)
  · rintro ((h | h) | h | h)
    · exact Or.inl (Or.inr ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2]⟩)
    · exact Or.inr (Or.inl ⟨by linarith [h.1], by linarith [h.2.2], by linarith [h.2.1]⟩)
    · exact Or.inl (Or.inl ⟨by linarith [h.1], by linarith [h.2.2], by linarith [h.2.1]⟩)
    · exact Or.inr (Or.inr ⟨by linarith [h.2.2], by linarith [h.1], by linarith [h.2.1]⟩)

theorem pinRotate_frontier (q : Point29) : pinRotate q ∈ frontier pinRegion ↔ q ∈ frontier pinRegion := by
  change q ∈ pinRotate ⁻¹' frontier pinRegion ↔ _
  have hR : pinRotate ⁻¹' pinRegion = pinRegion := Set.ext pinRotate_region
  rw [pinRotate.preimage_frontier, hR]

theorem pinRotate_interior (q : Point29) : pinRotate q ∈ interior pinRegion ↔ q ∈ interior pinRegion := by
  change q ∈ pinRotate ⁻¹' interior pinRegion ↔ _
  have hR : pinRotate ⁻¹' pinRegion = pinRegion := Set.ext pinRotate_region
  rw [pinRotate.preimage_interior, hR]

theorem pin_ear_interior {q : Point29}
    (hy : q.2 ≤ 0) (hl : q.2 < q.1) (hr : q.1 < 3 * q.2 + 2) :
    q ∈ interior pinRegion := by
  have hlop : IsOpen {u : Point29 | u.2 < u.1} :=
    isOpen_lt continuous_snd continuous_fst
  have hrop : IsOpen {u : Point29 | u.1 < 3 * u.2 + 2} :=
    isOpen_lt continuous_fst ((continuous_const.mul continuous_snd).add continuous_const)
  rw [mem_interior_iff_mem_nhds]
  by_cases hneg : q.2 < 0
  · have hyop : IsOpen {u : Point29 | u.2 < 0} := isOpen_lt continuous_snd continuous_const
    filter_upwards [hyop.mem_nhds hneg, hlop.mem_nhds hl, hrop.mem_nhds hr] with u huy hul hur
    exact pinRegion_mem_iff.mpr (Or.inl (Or.inl ⟨huy.le, hul.le, hur.le⟩))
  · have hyeq : q.2 = 0 := le_antisymm hy (le_of_not_gt hneg)
    have hx : 0 < q.1 := by linarith
    have hxy : q.1 + q.2 < 2 := by linarith
    have hxop : IsOpen {u : Point29 | 0 < u.1} := isOpen_lt continuous_const continuous_fst
    have hxyop : IsOpen {u : Point29 | u.1 + u.2 < 2} :=
      isOpen_lt (continuous_fst.add continuous_snd) continuous_const
    filter_upwards [hlop.mem_nhds hl, hrop.mem_nhds hr, hxop.mem_nhds hx, hxyop.mem_nhds hxy]
      with u hul hur hux huxy
    by_cases huy : u.2 ≤ 0
    · exact pinRegion_mem_iff.mpr (Or.inl (Or.inl ⟨huy, hul.le, hur.le⟩))
    · exact pinRegion_mem_iff.mpr (Or.inr (Or.inr ⟨hux.le, (le_of_not_ge huy), huxy.le⟩))

theorem pin_center_interior {q : Point29} (hx : 0 < q.1) (hy : 0 < q.2) (hxy : q.1 + q.2 < 2) :
    q ∈ interior pinRegion := by
  have hxop : IsOpen {u : Point29 | 0 < u.1} := isOpen_lt continuous_const continuous_fst
  have hyop : IsOpen {u : Point29 | 0 < u.2} := isOpen_lt continuous_const continuous_snd
  have hxyop : IsOpen {u : Point29 | u.1 + u.2 < 2} :=
    isOpen_lt (continuous_fst.add continuous_snd) continuous_const
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [hxop.mem_nhds hx, hyop.mem_nhds hy, hxyop.mem_nhds hxy] with u hux huy huxy
  exact pinRegion_mem_iff.mpr (Or.inr (Or.inr ⟨hux.le, huy.le, huxy.le⟩))

theorem pinRegion_interior_nonempty : (interior pinRegion).Nonempty :=
  ⟨((1 / 2 : ℝ), (1 / 2 : ℝ)), pin_center_interior (by norm_num) (by norm_num) (by norm_num)⟩

theorem pinRegion_nonconvex : ¬ Convex ℝ pinRegion := by
  intro hc
  have ha : pinVertex 0 ∈ pinRegion := by norm_num [pinRegion_mem_iff, pinVertex]
  have hb : pinVertex 3 ∈ pinRegion := by norm_num [pinRegion_mem_iff, pinVertex]
  exact pin_forbidden_midpoints.1
    (hc ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1))

theorem pin_first_outer_side_frontier {q : Point29} (hy : q.2 ≤ 0)
    (hline : q.1 = q.2) (hr : q.1 ≤ 3 * q.2 + 2) :
    q ∈ frontier pinRegion := by
  rw [frontier, pinRegion_compact.isClosed.closure_eq]
  refine ⟨pinRegion_mem_iff.mpr (Or.inl (Or.inl ⟨hy, hline.ge, hr⟩)), ?_⟩
  intro hi
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  let u : Point29 := (q.1 - ε / 2, q.2)
  have hu : u ∈ Metric.ball q ε := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    simp only [u, Real.dist_eq, sub_self, abs_zero]
    constructor
    · rw [show q.1 - ε / 2 - q.1 = -(ε / 2) by ring, abs_neg, abs_of_pos (by linarith)]
      linarith
    · exact hε
  rcases pinRegion_mem_iff.mp (hball hu) with ((h | h) | h | h)
  · have h' : q.2 ≤ q.1 - ε / 2 := h.2.1
    linarith
  · have h' : 2 ≤ q.1 - ε / 2 + q.2 := h.1
    linarith
  · have h' : 0 ≤ q.2 + 4 * (q.1 - ε / 2) := h.2.1
    linarith
  · have h' : 0 ≤ q.1 - ε / 2 := h.1
    linarith

theorem pin_second_outer_side_frontier {q : Point29} (hy : q.2 ≤ 0)
    (hl : q.2 ≤ q.1) (hline : q.1 = 3 * q.2 + 2) :
    q ∈ frontier pinRegion := by
  by_cases h0 : q.2 = 0
  · have hq : q = pinRotate ((0 : ℝ), (0 : ℝ)) := by
      apply Prod.ext
      · change q.1 = 2 - 0 - 0
        linarith
      · exact h0
    rw [hq, pinRotate_frontier]
    exact pin_first_outer_side_frontier (by norm_num) (by norm_num) (by norm_num)
  have hyn : q.2 < 0 := lt_of_le_of_ne hy h0
  have hxy : q.1 + q.2 < 2 := by linarith
  rw [frontier, pinRegion_compact.isClosed.closure_eq]
  refine ⟨pinRegion_mem_iff.mpr (Or.inl (Or.inl ⟨hy, hl, hline.le⟩)), ?_⟩
  intro hi
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
  let d := min (ε / 2) ((2 - q.1 - q.2) / 2)
  have hd : 0 < d := lt_min (by linarith) (by linarith)
  have hde : d ≤ ε / 2 := min_le_left _ _
  have hdxy : d ≤ ((2 - q.1 - q.2) / 2) := min_le_right _ _
  let u : Point29 := (q.1 + d, q.2)
  have hu : u ∈ Metric.ball q ε := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    simp only [u, Real.dist_eq, sub_self, abs_zero]
    constructor
    · rw [show q.1 + d - q.1 = d by ring, abs_of_pos hd]
      linarith
    · exact hε
  rcases pinRegion_mem_iff.mp (hball hu) with ((h | h) | h | h)
  · have h' : q.1 + d ≤ 3 * q.2 + 2 := h.2.2
    linarith
  · have h' : 2 ≤ q.1 + d + q.2 := h.1
    linarith
  · have hx : q.1 + d ≤ 0 := h.1
    have h' : 0 ≤ q.2 + 4 * (q.1 + d) := h.2.1
    linarith
  · exact hyn.not_ge h.2.1

theorem pin_first_edge_iff {q : Point29} :
    q ∈ convexHull ℝ (side29 6 pinVertex 0) ↔
      q.2 ≤ 0 ∧ q.1 = q.2 ∧ q.1 ≤ 3 * q.2 + 2 := by
  rw [side29, convexHull_pair, segment_eq_image_lineMap]
  have hmap (t : ℝ) : AffineMap.lineMap (pinVertex 0) (pinVertex ((0 + 1) % 6)) t =
      (-t, -t) := by
    apply Prod.ext <;>
      simp [AffineMap.lineMap_apply_module', pinVertex]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [hmap]
    have ht0 := ht.1
    have ht1 := ht.2
    exact ⟨by linarith, rfl, by linarith⟩
  · rintro ⟨hy, hxy, hr⟩
    refine ⟨-q.2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hmap]
    exact Prod.ext (by simpa using hxy.symm) (by simp)

theorem pin_second_edge_iff {q : Point29} :
    q ∈ convexHull ℝ (side29 6 pinVertex 1) ↔
      q.2 ≤ 0 ∧ q.2 ≤ q.1 ∧ q.1 = 3 * q.2 + 2 := by
  rw [side29, convexHull_pair, segment_eq_image_lineMap]
  have hmap (t : ℝ) : AffineMap.lineMap (pinVertex 1) (pinVertex ((1 + 1) % 6)) t =
      (3 * t - 1, t - 1) := by
    apply Prod.ext <;>
      simp [AffineMap.lineMap_apply_module', pinVertex] <;> ring
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [hmap]
    have ht0 := ht.1
    have ht1 := ht.2
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hy, hxy, hr⟩
    refine ⟨q.2 + 1, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hmap]
    exact Prod.ext (by dsimp; linarith) (by simp)

theorem pinRotate_vertex (i : ℕ) (hi : i < 6) :
    pinRotate (pinVertex i) = pinVertex ((i + 2) % 6) := by
  interval_cases i <;>
    apply Prod.ext <;> norm_num [pinRotate, pinVertex]

theorem pinRotate_lineMap (u v : Point29) (t : ℝ) :
    pinRotate (AffineMap.lineMap u v t) =
      AffineMap.lineMap (pinRotate u) (pinRotate v) t := by
  apply Prod.ext <;>
    simp [pinRotate, AffineMap.lineMap_apply_module', Prod.smul_fst, Prod.smul_snd] <;> ring

theorem pinRotate_side (i : ℕ) (hi : i < 6) (q : Point29) :
    q ∈ convexHull ℝ (side29 6 pinVertex i) ↔
      pinRotate q ∈ convexHull ℝ (side29 6 pinVertex ((i + 2) % 6)) := by
  have ha := pinRotate_vertex i hi
  have hb := pinRotate_vertex ((i + 1) % 6) (by omega)
  have he : ((i + 1) % 6 + 2) % 6 = (((i + 2) % 6) + 1) % 6 := by omega
  rw [he] at hb
  simp only [side29, convexHull_pair, segment_eq_image_lineMap, Set.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, by rw [pinRotate_lineMap, ha, hb]⟩
  · rintro ⟨t, ht, htq⟩
    exact ⟨t, ht, pinRotate.injective (by rw [pinRotate_lineMap, ha, hb, htq])⟩

def pinBoundary (q : Point29) : Prop :=
    ∃ i < 6, q ∈ convexHull ℝ (side29 6 pinVertex i)

theorem pinBoundary_rotate (q : Point29) : pinBoundary (pinRotate q) ↔ pinBoundary q := by
  constructor
  · rintro ⟨j, hj, hx⟩
    let i := (j + 4) % 6
    have hi : i < 6 := by dsimp [i]; omega
    have he : (i + 2) % 6 = j := by dsimp [i]; omega
    refine ⟨i, hi, (pinRotate_side i hi q).2 ?_⟩
    rwa [he]
  · rintro ⟨i, hi, hx⟩
    exact ⟨(i + 2) % 6, by omega, (pinRotate_side i hi q).1 hx⟩

theorem pin_ear_frontier_subset_boundary {q : Point29} (hf : q ∈ frontier pinRegion)
    (hy : q.2 ≤ 0) (hl : q.2 ≤ q.1) (hr : q.1 ≤ 3 * q.2 + 2) : pinBoundary q := by
  by_cases he : q.1 = q.2
  · exact ⟨0, by decide, pin_first_edge_iff.mpr ⟨hy, he, hr⟩⟩
  by_cases he' : q.1 = 3 * q.2 + 2
  · exact ⟨1, by decide, pin_second_edge_iff.mpr ⟨hy, hl, he'⟩⟩
  exact ((show q ∈ closure pinRegion \ interior pinRegion from hf).2
    (pin_ear_interior hy (lt_of_le_of_ne hl (Ne.symm he)) (lt_of_le_of_ne hr he'))).elim

theorem pinRotate_twice_coord (q : Point29) :
    pinRotate (pinRotate q) = (q.2, 2 - q.1 - q.2) := by
  apply Prod.ext
  · change 2 - (2 - q.1 - q.2) - q.1 = q.2
    ring
  · rfl

theorem pin_frontier_subset_boundary {q : Point29} (h : q ∈ frontier pinRegion) :
    pinBoundary q := by
  have hq : q ∈ pinRegion := by
    have hh := frontier_subset_closure h
    rwa [pinRegion_compact.isClosed.closure_eq] at hh
  have hr := (pinRotate_frontier q).mpr h
  have hrr := (pinRotate_frontier (pinRotate q)).mpr hr
  rcases pinRegion_mem_iff.mp hq with ((he | he) | he | he)
  · exact pin_ear_frontier_subset_boundary h he.1 he.2.1 he.2.2
  · have hs : pinBoundary (pinRotate (pinRotate q)) := by
      rw [pinRotate_twice_coord q] at hrr ⊢
      exact pin_ear_frontier_subset_boundary hrr
        (by dsimp; linarith [he.1]) (by dsimp; linarith [he.2.1]) (by dsimp; linarith [he.2.2])
    exact (pinBoundary_rotate q).mp ((pinBoundary_rotate (pinRotate q)).mp hs)
  · apply (pinBoundary_rotate q).mp
    exact pin_ear_frontier_subset_boundary hr
      (by simpa [pinRotate] using he.1)
      (by change q.1 ≤ 2 - q.1 - q.2; linarith [he.2.2])
      (by change 2 - q.1 - q.2 ≤ 3 * q.1 + 2; linarith [he.2.1])
  · obtain ⟨hx, hy, hxy⟩ := he
    by_cases hy0 : q.2 = 0
    · exact pin_ear_frontier_subset_boundary h (by linarith) (by linarith) (by linarith)
    by_cases hx0 : q.1 = 0
    · apply (pinBoundary_rotate q).mp
      apply pin_ear_frontier_subset_boundary hr
      · change q.1 ≤ 0
        linarith
      · change q.1 ≤ 2 - q.1 - q.2
        linarith
      · change 2 - q.1 - q.2 ≤ 3 * q.1 + 2
        linarith
    by_cases hxy0 : q.1 + q.2 = 2
    · apply (pinBoundary_rotate q).mp
      apply (pinBoundary_rotate (pinRotate q)).mp
      rw [pinRotate_twice_coord q] at hrr ⊢
      exact pin_ear_frontier_subset_boundary hrr
        (by dsimp; linarith) (by dsimp; linarith) (by dsimp; linarith)
    exact ((show q ∈ closure pinRegion \ interior pinRegion from h).2
      (pin_center_interior (lt_of_le_of_ne hx (Ne.symm hx0)) (lt_of_le_of_ne hy (Ne.symm hy0)) (lt_of_le_of_ne hxy hxy0))).elim

theorem pin_boundary_subset_frontier {q : Point29} (h : pinBoundary q) :
    q ∈ frontier pinRegion := by
  have base0 (u : Point29) (hu : u ∈ convexHull ℝ (side29 6 pinVertex 0)) :
      u ∈ frontier pinRegion := by
    obtain ⟨hy, hl, hr⟩ := pin_first_edge_iff.mp hu
    exact pin_first_outer_side_frontier hy hl hr
  have base1 (u : Point29) (hu : u ∈ convexHull ℝ (side29 6 pinVertex 1)) :
      u ∈ frontier pinRegion := by
    obtain ⟨hy, hl, hr⟩ := pin_second_edge_iff.mp hu
    exact pin_second_outer_side_frontier hy hl hr
  obtain ⟨i, hi, hx⟩ := h
  interval_cases i
  · exact base0 q hx
  · exact base1 q hx
  · exact (pinRotate_frontier q).mp ((pinRotate_frontier (pinRotate q)).mp
      (base0 _ ((pinRotate_side 4 (by decide) _).mp ((pinRotate_side 2 (by decide) _).mp hx))))
  · exact (pinRotate_frontier q).mp ((pinRotate_frontier (pinRotate q)).mp
      (base1 _ ((pinRotate_side 5 (by decide) _).mp ((pinRotate_side 3 (by decide) _).mp hx))))
  · exact (pinRotate_frontier q).mp (base0 _ ((pinRotate_side 4 (by decide) _).mp hx))
  · exact (pinRotate_frontier q).mp (base1 _ ((pinRotate_side 5 (by decide) _).mp hx))

theorem pin_side_inter_of_lt {i j : ℕ} (hij : i < j) (hj : j < 6) :
    convexHull ℝ (side29 6 pinVertex i) ∩ convexHull ℝ (side29 6 pinVertex j) =
      convexHull ℝ (side29 6 pinVertex i ∩ side29 6 pinVertex j) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro q ⟨hqi, hqj⟩
    simp only [side29, convexHull_pair, segment_eq_image_lineMap, Set.mem_image] at hqi hqj
    obtain ⟨s, hs, hqs⟩ := hqi
    obtain ⟨t, ht, hqt⟩ := hqj
    have hs0 : 0 ≤ s := hs.1
    have hs1 : s ≤ 1 := hs.2
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    have hxs := congrArg Prod.fst hqs
    have hys := congrArg Prod.snd hqs
    have hxt := congrArg Prod.fst hqt
    have hyt := congrArg Prod.snd hqt
    have hi : i < 6 := by omega
    interval_cases i <;> interval_cases j <;> try omega
    all_goals
      norm_num [pinVertex, AffineMap.lineMap_apply_module'] at hxs hys hxt hyt
    all_goals first | exfalso; linarith only [hxs,hys,hxt,hyt,hs0,hs1,ht0,ht1] | skip
    · have he : q = pinVertex 1 := by
        apply Prod.ext <;> norm_num [pinVertex] <;>
          linarith only [hxs, hys, hxt, hyt, hs0, hs1, ht0, ht1]
      rw [he]
      exact subset_convexHull ℝ _ ⟨by simp [side29], by simp [side29]⟩
    · have he : q = pinVertex 0 := by
        apply Prod.ext <;> norm_num [pinVertex] <;>
          linarith only [hxs, hys, hxt, hyt, hs0, hs1, ht0, ht1]
      rw [he]
      exact subset_convexHull ℝ _ ⟨by simp [side29], by simp [side29]⟩
    · have he : q = pinVertex 2 := by
        apply Prod.ext <;> norm_num [pinVertex] <;>
          linarith only [hxs, hys, hxt, hyt, hs0, hs1, ht0, ht1]
      rw [he]
      exact subset_convexHull ℝ _ ⟨by simp [side29], by simp [side29]⟩
    · have he : q = pinVertex 3 := by
        apply Prod.ext <;> norm_num [pinVertex] <;>
          linarith only [hxs, hys, hxt, hyt, hs0, hs1, ht0, ht1]
      rw [he]
      exact subset_convexHull ℝ _ ⟨by simp [side29], by simp [side29]⟩
    · have he : q = pinVertex 4 := by
        apply Prod.ext <;> norm_num [pinVertex] <;>
          linarith only [hxs, hys, hxt, hyt, hs0, hs1, ht0, ht1]
      rw [he]
      exact subset_convexHull ℝ _ ⟨by simp [side29], by simp [side29]⟩
    · have he : q = pinVertex 5 := by
        apply Prod.ext <;> norm_num [pinVertex] <;>
          linarith only [hxs, hys, hxt, hyt, hs0, hs1, ht0, ht1]
      rw [he]
      exact subset_convexHull ℝ _ ⟨by simp [side29], by simp [side29]⟩
  · intro q hq
    exact ⟨convexHull_mono Set.inter_subset_left hq, convexHull_mono Set.inter_subset_right hq⟩

theorem pinRegion_is_polygon : polygon29 6 pinVertex pinRegion := by
  refine ⟨by decide, ?_, ?_, pinRegion_compact, pinRegion_interior_nonempty, ?_⟩
  · intro i hi j hj heq
    exact pinVertex_injOn hi hj heq
  · intro i hi j hj hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact pin_side_inter_of_lt hij hj
    · simpa only [Set.inter_comm (convexHull ℝ (side29 6 pinVertex j)),
        Set.inter_comm (side29 6 pinVertex j)] using pin_side_inter_of_lt hji hi
  · intro q
    exact ⟨pin_frontier_subset_boundary, pin_boundary_subset_frontier⟩

theorem wishpool_solution : wishpool_target_prop :=
  ⟨6, pinVertex, pinRegion, pinRegion_is_polygon, pinRegion_nonconvex, pin_no_hamiltonian_path⟩
