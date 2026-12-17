import Mathlib
import Proofs.constructible_curve_infimum

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.U.main_hypotheses_bundle_automorphic_transfer_framework_2
open almost_complex_lattice_automorphic Matrix

section
variable {n : ℕ}

theorem rank_trace_formula_cubic (A : Matrix (Fin n) (Fin n) ℝ) (h : A ^ 3 = -A) : (A.rank : ℝ) = -(A ^ 2).trace := by
  set E : Matrix (Fin n) (Fin n) ℝ := -(A ^ 2) with hE
  have subalgebra_le_e : E * A = A := by
    rw [hE, neg_mul, ← pow_succ, h, neg_neg]
  have exp_cancel : A * -A = E := by rw [hE, mul_neg, ← sq]
  have fiber_product_construction : E * E = E := by
    calc E * E = -(A ^ 2) * E := rfl
      _ = -(A * (A * E)) := by rw [sq, neg_mul, mul_assoc]
      _ = -(A * A) := by
        rw [show A * E = -(A ^ 3) by rw [hE, mul_neg, ← pow_succ']]
        rw [h, neg_neg]
      _ = E := by rw [hE, sq]
  have hr : A.rank = E.rank := by
    apply le_antisymm
    · calc A.rank = (E * A).rank := by rw [subalgebra_le_e]
        _ ≤ E.rank := Matrix.rank_mul_le_left _ _
    · calc E.rank = (A * -A).rank := by rw [exp_cancel]
        _ ≤ A.rank := Matrix.rank_mul_le_left _ _
  have hi : IsIdempotentElem E.mulVecLin := by
    show E.mulVecLin * E.mulVecLin = E.mulVecLin
    rw [Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, fiber_product_construction]
  have ht : LinearMap.trace ℝ _ E.mulVecLin = (E.rank : ℝ) := (LinearMap.IsIdempotentElem.isProj_range _ hi).trace
  have height_of_pair_u_one : LinearMap.trace ℝ _ E.mulVecLin = E.trace := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin n)), LinearMap.toMatrix_eq_toMatrix',
      ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin']
  rw [hr, ← ht, height_of_pair_u_one, hE, Matrix.trace_neg]

variable (L : structure_alt_jac n)

theorem trace_continuity : Continuous fun J : Fin n → ℝ => -((ad L ℝ J) ^ 2).trace := by
  unfold ad
  fun_prop

theorem orbit_set_invariance {J J' : Fin n → ℝ} (h : J' ∈ affine_set L J) : affine_set L J' = affine_set L J :=
  (connectedComponentIn_eq h).symm

theorem dimension_invariance_orbit {J J' : Fin n → ℝ} (h : J' ∈ affine_set L J) : good_dim L J' = good_dim L J := by
  have hs : IsPreconnected (affine_set L J) := isPreconnected_connectedComponentIn
  have left_kernel_of_one_minus_eps : J ∈ affine_set L J := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨J', h⟩)
  have key : ∀ a ∈ affine_set L J, ∀ b ∈ affine_set L J, (ad L ℝ a).rank ≤ (ad L ℝ b).rank := by
    intro a ha b hb
    by_contra hlt
    replace hlt := Nat.lt_of_not_le hlt
    have hf := (trace_continuity L).continuousOn (s := affine_set L J)
    have boolean_component_weight : ∀ p ∈ affine_set L J, -((ad L ℝ p) ^ 2).trace = ((ad L ℝ p).rank : ℝ) := fun p hp =>
      (rank_trace_formula_cubic _ (connectedComponentIn_subset _ _ hp).1).symm
    have hmem : ((ad L ℝ b).rank : ℝ) + 1 / 2 ∈ Set.Icc (-((ad L ℝ b) ^ 2).trace) (-((ad L ℝ a) ^ 2).trace) := by
      rw [boolean_component_weight b hb, boolean_component_weight a ha]
      constructor
      · linarith
      · have : ((ad L ℝ b).rank : ℝ) + 1 ≤ (ad L ℝ a).rank := by exact_mod_cast hlt
        linarith
    obtain ⟨p, hp, h_selector_def⟩ := hs.intermediate_value hb ha hf hmem
    dsimp only at h_selector_def
    rw [boolean_component_weight p hp] at h_selector_def
    have h2 : ((2 * (ad L ℝ p).rank : ℕ) : ℝ) = ((2 * (ad L ℝ b).rank + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have h3 := Nat.cast_injective h2
    omega
  unfold good_dim
  rw [le_antisymm (key J' h J left_kernel_of_one_minus_eps) (key J left_kernel_of_one_minus_eps J' h)]

end

section
variable {n : ℕ} (L : structure_alt_jac n)

def eigenbasis_condition (data_structure_height_bounds_and_theta_series_approximation : Set (Fin n → ℝ)) (d : ℕ) (J : Fin n → ℝ) (B : Fin n → Fin d → ℂ) : Prop :=
  J ∈ data_structure_height_bounds_and_theta_series_approximation ∧ (ad L ℝ J).map Complex.ofReal * Matrix.of B = Complex.I • Matrix.of B ∧ (Matrix.of B).rank = d

def automorphic_form_growth_condition (data_structure_height_bounds_and_theta_series_approximation : Set (Fin n → ℝ)) (d : ℕ) (Γ : Subgroup (GL (Fin n) ℤ)) (k : ℕ) (f : (Fin n → Fin d → ℂ) → ℂ) : Prop :=
  AnalyticOn ℂ f {B | ∃ J, eigenbasis_condition L data_structure_height_bounds_and_theta_series_approximation d J B} ∧
  (∀ J B, eigenbasis_condition L data_structure_height_bounds_and_theta_series_approximation d J B → ∀ g : Matrix (Fin d) (Fin d) ℂ, g.det ≠ 0 →
    f (Matrix.of B * g) * g.det ^ k = f B) ∧
  (∀ γ ∈ Γ, ∀ J B, eigenbasis_condition L data_structure_height_bounds_and_theta_series_approximation d J B → f (γ.1.map (Int.cast : ℤ → ℂ) * Matrix.of B) = f B) ∧
  ∃ C : ℝ, ∀ J B, eigenbasis_condition L data_structure_height_bounds_and_theta_series_approximation d J B →
    ‖f B‖ ^ 2 * ‖((Matrix.of B)ᴴ * transpose_relation L ℂ * Matrix.of B).det‖ ^ k ≤ C

theorem automorphic_equiv_definition {J₀ : Fin n → ℝ} {Γ : Subgroup (GL (Fin n) ℤ)} {k : ℕ} {f : period_domain_seminorm_axiom_bundle L J₀ → ℂ} :
    modular_form_structure L J₀ Γ k f ↔ automorphic_form_growth_condition L (affine_set L J₀) (good_dim L J₀) Γ k f :=
  ⟨fun h => ⟨h.holo, h.wt, h.inv, h.bdd⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

def vanishing_locus_definition (data_structure_height_bounds_and_theta_series_approximation : Set (Fin n → ℝ)) (d : ℕ) (Γ : Subgroup (GL (Fin n) ℤ)) (W : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set ((Fin n → Fin d → ℂ) → ℂ), (∀ f ∈ T, ∃ k, automorphic_form_growth_condition L data_structure_height_bounds_and_theta_series_approximation d Γ k f) ∧
    W = {J ∈ data_structure_height_bounds_and_theta_series_approximation | ∀ f ∈ T, ∀ B, eigenbasis_condition L data_structure_height_bounds_and_theta_series_approximation d J B → f B = 0}

theorem vanishing_locus_equiv {J₀ : Fin n → ℝ} {Γ : Subgroup (GL (Fin n) ℤ)} {W : Set (Fin n → ℝ)} :
    ring_like_structure_on_relation L J₀ Γ W ↔ vanishing_locus_definition L (affine_set L J₀) (good_dim L J₀) Γ W :=
  ⟨fun ⟨T, hT, e⟩ => ⟨T, fun f hf => let ⟨k, hk⟩ := hT f hf; ⟨k, (automorphic_equiv_definition L).1 hk⟩, e⟩,
   fun ⟨T, hT, e⟩ => ⟨T, fun f hf => let ⟨k, hk⟩ := hT f hf; ⟨k, (automorphic_equiv_definition L).2 hk⟩, e⟩⟩

variable {L} {J J' : Fin n → ℝ} (h1 : affine_set L J' = affine_set L J) (h2 : good_dim L J' = good_dim L J)
include h1 h2

theorem vanishing_locus_orbit_invariance : ring_like_structure_on_relation L J' = ring_like_structure_on_relation L J := by
  funext Γ W
  apply propext
  rw [vanishing_locus_equiv, vanishing_locus_equiv, h1, h2]

theorem orbit_invariance : is_irreducible_component_irreducible_component_dimension_3 L J' = is_irreducible_component_irreducible_component_dimension_3 L J := by
  funext Γ W
  unfold is_irreducible_component_irreducible_component_dimension_3
  rw [vanishing_locus_orbit_invariance h1 h2]

theorem irreducible_chain_indices_independent_of_J : irreducible_chain_indices L J' = irreducible_chain_indices L J := by
  funext Γ W
  unfold irreducible_chain_indices
  rw [orbit_invariance h1 h2]

theorem dim_eq_for_J_and_J_prime : almost_complex_lattice_automorphic.dim L J' = almost_complex_lattice_automorphic.dim L J := by
  funext Γ W
  unfold almost_complex_lattice_automorphic.dim
  rw [irreducible_chain_indices_independent_of_J h1 h2]

omit h2 in
theorem submodule_restricted_set_independent_of_J : h_omega_set L J' = h_omega_set L J := by
  funext U
  unfold h_omega_set
  rw [h1]

omit h2 in
theorem quotient_set_condition_independent_of_J : schneider_transcendence_height L J' = schneider_transcendence_height L J := by
  funext Γ S
  unfold schneider_transcendence_height
  rw [submodule_restricted_set_independent_of_J h1]

theorem defect_error_independent_of_J : codimension_irreducible_component_dimension_3 L J' = codimension_irreducible_component_dimension_3 L J := by
  funext Γ W
  unfold codimension_irreducible_component_dimension_3
  rw [quotient_set_condition_independent_of_J h1, dim_eq_for_J_and_J_prime h1 h2]

theorem maximal_irreducible_component_invariance : is_maximal_irreducible_in L J' = is_maximal_irreducible_in L J := by
  funext Γ V W
  unfold is_maximal_irreducible_in
  rw [orbit_invariance h1 h2, defect_error_independent_of_J h1 h2]

omit h2 in
theorem admissible_transform_invariance : preserves_structure L J' = preserves_structure L J := by
  funext γ
  unfold preserves_structure
  rw [h1]

end

section
variable {n : ℕ} (L : structure_alt_jac n)
open MvPolynomial

def orbit_set_of_theta (data_structure_height_bounds_and_theta_series_approximation : Set (Fin n → ℝ)) (d : ℕ) {r : ℕ} (θ : Fin r → (Fin n → Fin d → ℂ) → ℂ) (W : Set (Fin n → ℝ)) :
    Set (Fin r → ℂ) :=
  {x | ∃ J ∈ W, ∃ B, eigenbasis_condition L data_structure_height_bounds_and_theta_series_approximation d J B ∧ ∃ s : ℂ, s ≠ 0 ∧ x = fun i => s * θ i B}

def good_condition_for_theta (data_structure_height_bounds_and_theta_series_approximation : Set (Fin n → ℝ)) (d : ℕ) (lv : ℕ → Subgroup (GL (Fin n) ℤ)) {r : ℕ}
    (θ : Fin r → (Fin n → Fin d → ℂ) → ℂ) (M R : ℕ) (ζ : ℂ) : Prop :=
  r ≤ R ∧
  (∃ k, 0 < k ∧ k ≤ R ∧ (∀ i, automorphic_form_growth_condition L data_structure_height_bounds_and_theta_series_approximation d (lv M) k (θ i)) ∧
    ∀ j f, automorphic_form_growth_condition L data_structure_height_bounds_and_theta_series_approximation d (lv M) (k * j) f → ∀ x ∈ orbit_set_of_theta L data_structure_height_bounds_and_theta_series_approximation d θ data_structure_height_bounds_and_theta_series_approximation, ∃ (e : ℕ) (P Q : MvPolynomial (Fin r) ℂ),
      P.IsHomogeneous (e + j) ∧ Q.IsHomogeneous e ∧ eval x Q ≠ 0 ∧
        ∀ J B, eigenbasis_condition L data_structure_height_bounds_and_theta_series_approximation d J B → f B * eval (θ · B) Q = eval (θ · B) P) ∧
  0 ∉ orbit_set_of_theta L data_structure_height_bounds_and_theta_series_approximation d θ data_structure_height_bounds_and_theta_series_approximation ∧
  (∀ J ∈ data_structure_height_bounds_and_theta_series_approximation, ∀ J' ∈ data_structure_height_bounds_and_theta_series_approximation, orbit_set_of_theta L data_structure_height_bounds_and_theta_series_approximation d θ {J} = orbit_set_of_theta L data_structure_height_bounds_and_theta_series_approximation d θ {J'} → ∃ γ ∈ lv M, J' = multiplicative_action_instance γ J) ∧
  (∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ fast_growing_bounds_algebraic.spectral_gap_data R P ∧ aeval (fun _ => ζ) P = 0) ∧
  ∃ 𝓔 𝓧 : Set (MvPolynomial (Option (Fin r)) ℤ), (∀ P ∈ 𝓔 ∪ 𝓧, fast_growing_bounds_algebraic.spectral_gap_data R P) ∧ orbit_set_of_theta L data_structure_height_bounds_and_theta_series_approximation d θ data_structure_height_bounds_and_theta_series_approximation =
    {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧ ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0}

theorem iff_good_condition {J₀ : Fin n → ℝ} {r : ℕ} {θ : Fin r → period_domain_seminorm_axiom_bundle L J₀ → ℂ} {M R : ℕ} {ζ : ℂ} :
    fast_growing_bounds_algebraic.presentation_data_descent_data_frobenius_lifting L J₀ θ M R ζ ↔ good_condition_for_theta L (affine_set L J₀) (good_dim L J₀) (fast_growing_bounds_algebraic.tag_of L J₀) θ M R ζ :=
  ⟨fun h => ⟨h.card, (let ⟨k, a, b, c, e⟩ := h.form
      ⟨k, a, b, fun i => (automorphic_equiv_definition L).1 (c i), fun j f hf => e j f ((automorphic_equiv_definition L).2 hf)⟩), h.ne, h.sep, h.alg, h.eqn⟩,
   fun ⟨a, ⟨k, b, c, e, g⟩, p, q, s, t⟩ =>
     ⟨a, ⟨k, b, c, fun i => (automorphic_equiv_definition L).2 (e i), fun j f hf => g j f ((automorphic_equiv_definition L).1 hf)⟩, p, q, s, t⟩⟩

def vanishing_set_by_polynomials (data_structure_height_bounds_and_theta_series_approximation : Set (Fin n → ℝ)) (d : ℕ) {r : ℕ} (θ : Fin r → (Fin n → Fin d → ℂ) → ℂ) (K : Set ℂ) (δ : ℝ)
    (V : Set (Fin n → ℝ)) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial (Fin r) ℂ), (∀ P ∈ 𝒢, (P.totalDegree : ℝ) ≤ δ ∧ ∀ m, P.coeff m ∈ K) ∧
    V = {J ∈ data_structure_height_bounds_and_theta_series_approximation | ∀ P ∈ 𝒢, ∀ x ∈ orbit_set_of_theta L data_structure_height_bounds_and_theta_series_approximation d θ {J}, eval x P = 0}

def decomposition_property_ackermann_dominated_approximation (data_structure_height_bounds_and_theta_series_approximation : Set (Fin n → ℝ)) (d : ℕ) (good_pair_relation ultraproduct_valuation_hierarchy : Set (Fin n → ℝ) → Set (Fin n → ℝ) → Prop)
    (is_toric_image_set : Set (Fin n → ℝ) → Prop) (unit_ball_characterization : ℝ → Set (Fin n → ℝ) → Prop) {r : ℕ} (θ : Fin r → (Fin n → Fin d → ℂ) → ℂ)
    (K : Set ℂ) (ω ω' : ℝ) (V : Set (Fin n → ℝ)) : Prop :=
  {W | good_pair_relation V W}.Finite ∧ ({W | good_pair_relation V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, good_pair_relation V W → (∃ Z, vanishing_set_by_polynomials L data_structure_height_bounds_and_theta_series_approximation d θ K ω Z ∧ ultraproduct_valuation_hierarchy W Z) ∧
      ∃ S, IsLeast {S | is_toric_image_set S ∧ W ⊆ S} S ∧ unit_ball_characterization ω' S

def inductive_hypothesis_for_subgroups (data_structure_height_bounds_and_theta_series_approximation : Set (Fin n → ℝ)) (d : ℕ) (lv : ℕ → Subgroup (GL (Fin n) ℤ))
    (compatible_subring_structure : Subgroup (GL (Fin n) ℤ) → Set (Fin n → ℝ) → Prop)
    (good_pair_relation ultraproduct_valuation_hierarchy : Subgroup (GL (Fin n) ℤ) → Set (Fin n → ℝ) → Set (Fin n → ℝ) → Prop)
    (is_toric_image_set : Subgroup (GL (Fin n) ℤ) → Set (Fin n → ℝ) → Prop) (unit_ball_characterization : Subgroup (GL (Fin n) ℤ) → ℝ → Set (Fin n → ℝ) → Prop)
    {r : ℕ} (θ : Fin r → (Fin n → Fin d → ℂ) → ℂ) (M : ℕ) (ζ : ℂ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ : Subgroup (GL (Fin n) ℤ), lv M ≤ Γ → Γ ≤ lv 1 → ∀ V, compatible_subring_structure Γ V →
    (∃ (δ D : ℕ) (K : IntermediateField ℚ ℂ), fast_growing_bounds_algebraic.graded_finite_generation D K ∧ ζ ∈ K ∧ vanishing_set_by_polynomials L data_structure_height_bounds_and_theta_series_approximation d θ K δ V) ∧
    ∀ (δ D e : ℕ) (K : IntermediateField ℚ ℂ), 0 < e → fast_growing_bounds_algebraic.graded_finite_generation D K → ζ ∈ K → vanishing_set_by_polynomials L data_structure_height_bounds_and_theta_series_approximation d θ K δ V →
      decomposition_property_ackermann_dominated_approximation L data_structure_height_bounds_and_theta_series_approximation d (good_pair_relation Γ) (ultraproduct_valuation_hierarchy Γ) (is_toric_image_set Γ) (unit_ball_characterization Γ) θ K (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) V

theorem iff_inductive_hypothesis {J₀ : Fin n → ℝ} {r : ℕ} {θ : Fin r → period_domain_seminorm_axiom_bundle L J₀ → ℂ} {M : ℕ} {ζ : ℂ} {C : ℕ → ℕ → ℕ} {κ : ℕ} :
    fast_growing_bounds_algebraic.height_bounded_by L J₀ θ M ζ C κ ↔ inductive_hypothesis_for_subgroups L (affine_set L J₀) (good_dim L J₀) (fast_growing_bounds_algebraic.tag_of L J₀) (ring_like_structure_on_relation L J₀) (is_maximal_irreducible_in L J₀)
      (fast_growing_bounds_algebraic.supported_on_finset L J₀) (schneider_transcendence_height L J₀) (fast_growing_bounds_algebraic.lattice_invariant_set L J₀) θ M ζ C κ := Iff.rfl

theorem transport_across_equal_parameters {data_structure_height_bounds_and_theta_series_approximation h_set : Set (Fin n → ℝ)} {d d' : ℕ} {lv step_function_half : ℕ → Subgroup (GL (Fin n) ℤ)}
    {compatible_subring_structure ring_like_rel : Subgroup (GL (Fin n) ℤ) → Set (Fin n → ℝ) → Prop}
    {good_pair_relation h_min_prime ultraproduct_valuation_hierarchy h_measure_param : Subgroup (GL (Fin n) ℤ) → Set (Fin n → ℝ) → Set (Fin n → ℝ) → Prop}
    {is_toric_image_set nullstellensatz_hyp : Subgroup (GL (Fin n) ℤ) → Set (Fin n → ℝ) → Prop}
    {unit_ball_characterization unit_ball_char : Subgroup (GL (Fin n) ℤ) → ℝ → Set (Fin n → ℝ) → Prop}
    (e1 : h_set = data_structure_height_bounds_and_theta_series_approximation) (e2 : d' = d) (g_inverse_lipschitz : step_function_half = lv) (eventually_property_c_at_top : ring_like_rel = compatible_subring_structure) (bounded_height_and_index_main_implication : h_min_prime = good_pair_relation) (nonzero_weight_existence_main_implication_chains_2 : h_measure_param = ultraproduct_valuation_hierarchy)
    (h_weight_2 : nullstellensatz_hyp = is_toric_image_set) (opaque_ten_hypothesis_implication_chain : unit_ball_char = unit_ball_characterization) {r M R : ℕ} {ζ : ℂ} {C : ℕ → ℕ → ℕ} {κ : ℕ}
    (θ' : Fin r → (Fin n → Fin d' → ℂ) → ℂ) (hm : good_condition_for_theta L h_set d' step_function_half θ' M R ζ)
    (hb : inductive_hypothesis_for_subgroups L h_set d' step_function_half ring_like_rel h_min_prime h_measure_param nullstellensatz_hyp unit_ball_char θ' M ζ C κ) :
    ∃ θ : Fin r → (Fin n → Fin d → ℂ) → ℂ, good_condition_for_theta L data_structure_height_bounds_and_theta_series_approximation d lv θ M R ζ ∧ inductive_hypothesis_for_subgroups L data_structure_height_bounds_and_theta_series_approximation d lv compatible_subring_structure good_pair_relation ultraproduct_valuation_hierarchy is_toric_image_set unit_ball_characterization θ M ζ C κ := by
  subst e1 e2 g_inverse_lipschitz eventually_property_c_at_top bounded_height_and_index_main_implication nonzero_weight_existence_main_implication_chains_2 h_weight_2 opaque_ten_hypothesis_implication_chain
  exact ⟨θ', hm, hb⟩

def vanishing_set_by_functions (data_structure_height_bounds_and_theta_series_approximation : Set (Fin n → ℝ)) (d : ℕ) (Γ : Subgroup (GL (Fin n) ℤ)) (δ : ℕ) (V : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set ((Fin n → Fin d → ℂ) → ℂ), (∀ f ∈ T, ∃ k ≤ δ, automorphic_form_growth_condition L data_structure_height_bounds_and_theta_series_approximation d Γ k f) ∧
    V = {J ∈ data_structure_height_bounds_and_theta_series_approximation | ∀ f ∈ T, ∀ B, eigenbasis_condition L data_structure_height_bounds_and_theta_series_approximation d J B → f B = 0}

theorem iff_ackermann_dominated_approximation {J₀ : Fin n → ℝ} {Γ : Subgroup (GL (Fin n) ℤ)} {δ : ℕ} {V : Set (Fin n → ℝ)} :
    fast_growing_bounds_algebraic.involutive_structure L J₀ Γ δ V ↔ vanishing_set_by_functions L (affine_set L J₀) (good_dim L J₀) Γ δ V :=
  ⟨fun ⟨T, hT, e⟩ => ⟨T, fun f hf => let ⟨k, hk, hk'⟩ := hT f hf; ⟨k, hk, (automorphic_equiv_definition L).1 hk'⟩, e⟩,
   fun ⟨T, hT, e⟩ => ⟨T, fun f hf => let ⟨k, hk, hk'⟩ := hT f hf; ⟨k, hk, (automorphic_equiv_definition L).2 hk'⟩, e⟩⟩

variable {L} {J J' : Fin n → ℝ} (h1 : affine_set L J' = affine_set L J) (h2 : good_dim L J' = good_dim L J)
include h1 h2

theorem indep_J_ackermann_dominated_approximation_2 : fast_growing_bounds_algebraic.involutive_structure L J' = fast_growing_bounds_algebraic.involutive_structure L J := by
  funext Γ δ V
  apply propext
  rw [iff_ackermann_dominated_approximation, iff_ackermann_dominated_approximation, h1, h2]

theorem indep_J_ackermann_dominated_approximation_3 : fast_growing_bounds_algebraic.supported_on_finset L J' = fast_growing_bounds_algebraic.supported_on_finset L J := by
  funext Γ W Z
  unfold fast_growing_bounds_algebraic.supported_on_finset
  rw [orbit_invariance h1 h2]

omit h2 in
theorem indep_J_ackermann_dominated_approximation_4 : fast_growing_bounds_algebraic.lattice_invariant_set L J' = fast_growing_bounds_algebraic.lattice_invariant_set L J := by
  funext Γ ω S
  unfold fast_growing_bounds_algebraic.lattice_invariant_set
  rw [submodule_restricted_set_independent_of_J h1]

omit h2 in
theorem indep_J_ackermann_dominated_approximation_5 : fast_growing_bounds_algebraic.tag_of L J' = fast_growing_bounds_algebraic.tag_of L J := by
  funext M
  unfold fast_growing_bounds_algebraic.tag_of
  rw [admissible_transform_invariance h1]

end

theorem lifting_property_established : period_axiom := by
  intro n L J left_kernel_of_one_minus_eps J' hJ'
  have h1 := orbit_set_invariance L hJ'
  have h2 := dimension_invariance_orbit L hJ'
  refine ⟨fun Γ s c => ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · unfold fast_growing_bounds_algebraic.witt_eval2_map_commute at h ⊢
    rw [admissible_transform_invariance h1]
    exact h
  · unfold fast_growing_bounds_algebraic.bounded_finiteness_of_irreducible_components at h ⊢
    rw [vanishing_locus_orbit_invariance h1 h2, indep_J_ackermann_dominated_approximation_2 h1 h2, maximal_irreducible_component_invariance h1 h2, indep_J_ackermann_dominated_approximation_3 h1 h2] at h
    exact h
  · intro M R r θ' ζ c k hm hb
    obtain ⟨θ, a, b⟩ := transport_across_equal_parameters L h1 h2 (indep_J_ackermann_dominated_approximation_5 h1) (vanishing_locus_orbit_invariance h1 h2) (maximal_irreducible_component_invariance h1 h2)
      (indep_J_ackermann_dominated_approximation_3 h1 h2) (quotient_set_condition_independent_of_J h1) (indep_J_ackermann_dominated_approximation_4 h1) θ' ((iff_good_condition L).1 hm) hb
    exact ⟨θ, (iff_good_condition L).2 a, b⟩

end fast_growing_bounds_algebraic.U.main_hypotheses_bundle_automorphic_transfer_framework_2
