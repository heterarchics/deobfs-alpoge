import Proofs.transcendence_hypotheses_bundle

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding.frame_solution_construction

open Module reduced_basis_valuation IntermediateField special_subvariety_dynamical_conjectures scheme_height_bounds scheme_height_bounds.matrix_step_function_data_structure scheme_height_bounds.ultraproduct_transfer_framework
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem frame_x_not_in_image (X : Frame k K) (c : k) : X.x ≠ algebraMap k K c := fun h => by
  have := X.hD
  rw [h, Derivation.map_algebraMap] at this
  exact zero_ne_one this

theorem frame_sum_formula (h : height_axioms_hold_transcendence_main_implications) [alg_closed_char_zero_with_transcendental_ext k K] (X : Frame k K) : element_degree_as_nat k X.x = degree_2 X :=
  ((h k K).rank X.x (frame_x_not_in_image X)).1

theorem agrees_on_finset_iff (X : Frame k K) (s w L : ℕ) : approximation_conditions_one_point_action_gl_transform X s w L ↔ ∃ d ≤ L, degree_2 X ≤ d ∧ s * w * d + s + d ≤ L := by
  unfold approximation_conditions_one_point_action_gl_transform
  refine ⟨fun h => ⟨degree_2 X, by omega, le_rfl, h⟩, fun ⟨d, _, h1, h2⟩ => ?_⟩
  have := Nat.mul_le_mul_left (s * w) h1
  omega

theorem leading_exponent_weight_max {n₀ n₁ w : ℕ} (h : w ∈ weight_set n₀ n₁) : w ≤ 2 * n₀ + n₁ + 2 := by
  simp only [weight_set, Finset.mem_insert, Finset.mem_singleton] at h
  omega

theorem partial_fraction_uniqueness [Infinite k] {s : ℕ} {b r r' : Fin s → k} (hb : Function.Injective b)
    (h : ∀ c ∉ Set.range b, ∑ i, r i / (c - b i) = ∑ i, r' i / (c - b i)) : r = r' := by
  have ev : ∀ (r : Fin s → k) c, (Val.fraction_ring_representation b r).eval c = ∑ i, r i * ∏ j ∈ Finset.univ.erase i, (c - b j) := by
    intro r c
    simp [Val.fraction_ring_representation, Polynomial.eval_finsetSum, Polynomial.eval_prod]
  have off : ∀ (r : Fin s → k), ∀ c ∉ Set.range b, (Val.fraction_ring_representation b r).eval c = (∑ i, r i / (c - b i)) * ∏ j, (c - b j) := by
    intro r c hc
    rw [ev, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : c - b i ≠ 0 := sub_ne_zero.2 fun e => hc ⟨i, e.symm⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    field_simp
  have on : ∀ (r : Fin s → k) i, (Val.fraction_ring_representation b r).eval (b i) = r i * ∏ j ∈ Finset.univ.erase i, (b i - b j) := by
    intro r i
    rw [ev]
    refine Finset.sum_eq_single i (fun l _ hl => ?_) (by simp)
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hl.symm, Finset.mem_univ i⟩) (sub_self _), mul_zero]
  have e : Val.fraction_ring_representation b r = Val.fraction_ring_representation b r' := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.finite_range b).infinite_compl.mono fun c hc => ?_)
    show _ = _
    rw [off r c hc, off r' c hc, h c hc]
  funext i
  have := on r i
  rw [e, on] at this
  exact (mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun j hj =>
    sub_ne_zero.2 fun e => (Finset.mem_erase.1 hj).1 (hb e).symm) this).symm

theorem frame_coefficient_characterization (h : Val.entropy_admissibility) [alg_closed_char_zero_with_transcendental_ext k K] [Infinite k] {X : Frame k K} {s : ℕ} {b : Fin s → k} (hb : tower_solution X b)
    {φ : K} (hφ : φ ∈ X.R 2 0) (u : Fin s → k) (a : k) : a = prod_mk_2 X b u φ ↔ ∃ r : Fin s → k,
      (∀ c, c ∉ Set.range b → (fiber_sum_evaluation X c fun y => y.val φ) = ∑ i, r i / (c - b i)) ∧ a = ∑ i, u i * r i := by
  have h1 := (h.residue_sum_formula k K X s b hb φ hφ).2
  rw [(h.traceForm k K X s b hb φ hφ).2.2.2 u]
  refine ⟨fun e => ⟨_, h1, e⟩, fun ⟨r, h2, e⟩ => ?_⟩
  rw [e, partial_fraction_uniqueness hb.inj fun c hc => (h2 c hc).symm.trans (h1 c hc)]

theorem frame_interpolation_equivalence (X : Frame k K) (z : Fin 2 → K) {s r : ℕ} (b : Fin s → k) (f : Fin r → K) (N : ℕ) :
    (∃ J : Fin r → ℕ × ℕ × ℕ, (∀ j, J j ≤ (N, N, N) ∧ ((J j).1 : k) ∉ Set.range b) ∧
      ∀ i j, weighted_step_sum X z (J j) (f i) = if i = j then 1 else 0) ↔
    ∀ j, ∃ t : Fin (N + 1) × Fin (N + 1) × Fin (N + 1), ((t.1 : ℕ) : k) ∉ Set.range b ∧
      ∀ i, weighted_step_sum X z (t.1, t.2.1, t.2.2) (f i) = ((if i = j then 1 else 0 : ℕ) : k) := by
  constructor
  · rintro ⟨J, h1, h2⟩ j
    obtain ⟨⟨a, a', a''⟩, c⟩ := h1 j
    exact ⟨(⟨_, Nat.lt_succ_of_le a⟩, ⟨_, Nat.lt_succ_of_le a'⟩, ⟨_, Nat.lt_succ_of_le a''⟩), c, fun i => by
      simpa using h2 i j⟩
  · intro h
    choose t h1 h2 using h
    exact ⟨fun j => ((t j).1, (t j).2.1, (t j).2.2), fun j => ⟨⟨Nat.le_of_lt_succ (t j).1.2,
      Nat.le_of_lt_succ (t j).2.1.2, Nat.le_of_lt_succ (t j).2.2.2⟩, h1 j⟩, fun i j => by simpa using h2 j i⟩

def local_data_update {g n₀ n₁ : ℕ} (f : graded_index_type g n₀ n₁ → K) (w : ℕ) (i : Fin (dim g w)) : K :=
  if h : w ∈ weight_set n₀ n₁ then f ⟨⟨w, h⟩, i⟩ else 0

theorem extend_by_zero_agrees {g n₀ n₁ : ℕ} (f : graded_index_type g n₀ n₁ → K) (j : graded_index_type g n₀ n₁) : local_data_update f j.1 j.2 = f j :=
  dite_eq_left j.1.2

theorem zero_extension_preserves_condition {g n₀ n₁ N L s : ℕ} {z : Fin 2 → K} {X : Frame k K} {b : Fin s → k}
    {e : ∀ w, Fin (dim g w) → K} (h : frame_branch_basis_condition g n₀ n₁ N L z X b e) :
    frame_branch_basis_condition g n₀ n₁ N L z X b (local_data_update fun j : graded_index_type g n₀ n₁ => e j.1 j.2) := by
  refine ⟨h.low, h.genus_2, h.x, h.branch, h.ne, h.submodule_family_from_aux, fun w hw => ?_⟩
  have : local_data_update (fun j : graded_index_type g n₀ n₁ => e j.1 j.2) w = e w := funext fun i => dite_eq_left hw
  rw [this]
  exact h.basis w hw

theorem height_bound_in_frame (h : height_axioms_hold_transcendence_main_implications) (hf : frame_properties_hold) [alg_closed_char_zero_with_transcendental_ext k K] {g n₀ n₁ N s : ℕ} {z : Fin 2 → K} {X : Frame k K}
    {b : Fin s → k} {f : graded_index_type g n₀ n₁ → K} (F : frame_branch_basis_condition g n₀ n₁ N N z X b (local_data_update f)) (j : graded_index_type g n₀ n₁) :
    element_degree_as_nat k (f j) ≤ (2 * n₀ + n₁ + 2) * (2 * g + 2 * N) := by
  have m : f j ∈ X.R (j.1 : ℕ) 0 := by
    rw [← (F.basis j.1 j.1.2).1.2, ← extend_by_zero_agrees f j]
    exact Submodule.subset_span ⟨j.2, rfl⟩
  refine ((hf k K).form X j.1 _ m).trans (Nat.mul_le_mul (leading_exponent_weight_max j.1.2) ?_)
  have := F.card
  rw [F.genus_2, frame_sum_formula h]
  omega

open MvPolynomial in
theorem partial_derivative_degree_bound_frame_solution_construction {σ : Type} (p : MvPolynomial σ ℤ) (i : σ) {a : ℕ} (h : mv_poly_size p ≤ a) :
    mv_poly_size (pderiv i p) ≤ a + a * a := by
  unfold mv_poly_size at h ⊢
  have mem : ∀ m ∈ (pderiv i p).support, m + Finsupp.single i 1 ∈ p.support := fun m hm => by
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    rw [coeff_pderiv] at hm
    exact left_ne_zero_of_mul hm
  have le : ∀ m ∈ (pderiv i p).support, (m.sum fun _ e => e) + 1 ≤ a := fun m hm => by
    have := le_totalDegree (mem m hm)
    rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl] at this
    omega
  refine Nat.add_le_add (Finset.sup_le fun m hm => Nat.le_of_succ_le (le m hm)) ?_
  calc _ ≤ ∑ m ∈ (pderiv i p).support, (p.coeff (m + Finsupp.single i 1)).natAbs * a :=
        Finset.sum_le_sum fun m hm => by
          rw [coeff_pderiv, Int.natAbs_mul]
          refine Nat.mul_le_mul_left _ (le_trans ?_ (le m hm))
          have : m i ≤ m.sum fun _ e => e := Finsupp.le_degree i m
          omega
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      refine Nat.mul_le_mul_right _ (le_trans ?_ ((Nat.le_add_left _ _).trans h))
      rw [← Finset.sum_image (f := fun m => (p.coeff m).natAbs) (g := fun m => m + Finsupp.single i 1)
        fun _ _ _ _ e => add_right_cancel e]
      exact Finset.sum_le_sum_of_subset (Finset.image_subset_iff.2 mem)

end bounded_height_framework.algebraic_independence_bounding.frame_solution_construction
