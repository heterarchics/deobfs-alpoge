import Proofs.alternating_bilinear_intertwining
import Proofs.unitary_rep_lcssa_transfer
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.filtration_structure_filtration_weight_decomposition
open Matrix Set almost_complex_lattice_automorphic.algebraic_group_decomposition.to_real_block_matrix
open IsNilpotent (exp)
variable {n : ℕ} {K : Type} [Field K] [CharZero K] {A : analytic_continuation_data n K} {g g' ω ω' ε : sq_matrix n K} {h s x y : vec_2 n K} {c d : Fin n → ℤ}
variable (A) in
def LT_condition_structure : Subalgebra K (sq_matrix n K) := .centralizer K (range A)
theorem mem_centralizer_iff_commute_eigenspace_valuation_conjugation : ω ∈ LT_condition_structure A ↔ ∀ x, A x * ω = ω * A x := forall_mem_range
theorem embed_commutes_with_matrix_action (w : ω ∈ LT_condition_structure A) (x y) : A x *ᵥ ω *ᵥ y = ω *ᵥ A x *ᵥ y := by rw [mulVec_mulVec, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 w, mulVec_mulVec]
theorem alternating_form_structure.ad_embed_eq_mapMatrix (l : alternating_form_structure A) (w : ω ∈ LT_condition_structure A) (x) : A (ω *ᵥ x) = ω * A x := Matrix.ext_of_mulVec_single fun b => by
  rw [l.alt, embed_commutes_with_matrix_action w, ← mulVec_neg, ← l.alt, mulVec_mulVec]
theorem alternating_form_structure.centralizer_elements_commute_under_action (l : alternating_form_structure A) (w : ω ∈ LT_condition_structure A) (w' : ω' ∈ LT_condition_structure A) (x) : ω *ᵥ ω' *ᵥ x = ω' *ᵥ ω *ᵥ x := sub_eq_zero.1 (l.inj (by
  rw [map_sub, l.ad_embed_eq_mapMatrix w, ← mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 w, l.ad_embed_eq_mapMatrix w', l.ad_embed_eq_mapMatrix w', l.ad_embed_eq_mapMatrix w, mul_assoc, mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 w, sub_self]))
theorem commuting_element_in_eigenspace_zero (e : mk_derivative_from_leibniz K c * g = g * mk_derivative_from_leibniz K c) : g ∈ theta_function_properties_trace_identities_and_valuation_bounds K c {0} := fun a b f => by
  have := matrix_eq_entrywise e a b
  rw [mk_derivative_from_leibniz, diagonal_mul, mul_diagonal] at this
  exact (mul_eq_zero.1 (show ((c a - c b : ℤ) : K) * g a b = 0 by push_cast; linear_combination this)).resolve_left (Int.cast_ne_zero.2 f)
theorem mem_eigenspace_iff_scalar_eigenvalue {k : ℤ} : y ∈ vector_weight_support K c {k} ↔ mk_derivative_from_leibniz K c *ᵥ y = (k : K) • y := ⟨fun a => funext fun b => by
    rw [mk_derivative_from_leibniz, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases f : c b = k
    · rw [f]
    · rw [a b f, mul_zero, mul_zero], fun e b f => by
  have := congrFun e b
  rw [mk_derivative_from_leibniz, mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at this
  exact (mul_eq_mul_right_iff.1 this).resolve_left fun z => f (Int.cast_injective z)⟩
theorem nonzero_eigenvector_implies_nilpotent (r : jacobian_criterion_structure A d) {k : ℤ} (a : y ∈ vector_weight_support K d {k}) (e : k ≠ 0) : IsNilpotent (A y) :=
  e.lt_or_gt.elim (fun c => negative_degree_matrix_nilpotent (adjugate_maps_filtration r fun b f => a b fun z => f (lt_of_eq_of_lt z c))) fun c =>
    negative_degree_matrix_nilpotent (d := -d) (adjugate_maps_filtration (fun i a b z => by simp only [Pi.neg_apply, r i a b z, neg_add]) fun b f => a b fun z =>
      f (neg_neg_of_pos (lt_of_lt_of_eq c z.symm)))
theorem alternating_form_structure.digit_weighted_with_piecewise_gamma (l : alternating_form_structure A) (r : jacobian_criterion_structure A c) : ∃ s, A s = mk_derivative_from_leibniz K c := (l.ad_surjective fun x => by
  rw [linear_expansion_of_A x, linear_expansion_of_A, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Matrix.ext fun a b => ?_
  simp only [mk_derivative_from_leibniz, mulVec_diagonal, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  by_cases z : A (Pi.single i 1) a b = 0
  · simp [z]
  · rw [r i a b z]; push_cast; ring).imp fun _ => Eq.symm
abbrev auxiliary_element_data (B : sq_matrix n K) : Prop := ⨆ i : ℤ, Module.End.eigenspace B.mulVecLin i = ⊤
theorem invertible_intertwining_implies_diagonalizable {B : sq_matrix n K} (e : g * g' = 1) (f : g * mk_derivative_from_leibniz K c = B * g) : auxiliary_element_data B := eq_top_iff.2 fun v _ => by
  rw [← one_mulVec v, ← e, ← mulVec_mulVec, pi_eq_sum_univ' (g' *ᵥ v), mulVec_sum]
  refine sum_mem fun b _ => Submodule.mem_iSup_of_mem (c b) (Module.End.mem_eigenspace_iff.2 ?_)
  rw [mulVecLin_apply, mulVec_mulVec, ← f, ← mulVec_mulVec, mulVec_smul, mk_derivative_from_leibniz, diagonal_mul_single_eq_smul, smul_comm, mulVec_smul]
theorem low {E X Y : sq_matrix n K} (z : IsNilpotent E) (r1 : E * X = X * E + Y) (r2 : E * Y = Y * E - (2 : K) • E) {v w : vec_2 n K} (k i : ℕ)
    (p : 0 < k + i) (a : E *ᵥ v = 0) (b : Y *ᵥ v = -((k : K) • v)) (e : E ^ i *ᵥ w = v) : v = 0 := by
  have : ∀ j : ℕ, ∃ w, E ^ (i + j) *ᵥ w = v := fun j => by
    induction j with
    | zero => exact ⟨w, e⟩
    | succ j ih =>
      obtain ⟨w, hw⟩ := ih
      have := congrArg (· *ᵥ w) (power_commutator_identity r1 r2 (i + j))
      have a' : E ^ (i + j + 1) *ᵥ w = 0 := by rw [pow_succ', ← mulVec_mulVec, hw, a]
      simp only [sub_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, a', hw, mulVec_zero, b] at this
      have q : (i + j + 1 : K) ≠ 0 := by exact_mod_cast (i + j).succ_ne_zero
      have q' : (k + i + j : K) ≠ 0 := by exact_mod_cast (show k + i + j ≠ 0 by omega)
      refine ⟨(-((i + j + 1) * (k + i + j) : K)⁻¹) • X *ᵥ w, ?_⟩
      rw [mulVec_smul, ← add_assoc, this]
      match_scalars; field_simp; ring
  obtain ⟨j, hj⟩ := z
  obtain ⟨w, hw⟩ := this j
  rw [← hw, pow_add, hj, mul_zero, zero_mulVec]
variable (A d) in
def cyclic_vector_property_cartan_subalgebra_spectral : AddSubgroup (Fin n → ℤ) where
  carrier := {c | jacobian_criterion_structure A c ∧ ∀ a, d a = 0 → c a = 0}
  zero_mem' := ⟨fun _ _ _ _ => rfl, fun _ _ => rfl⟩
  add_mem' := fun p q => ⟨fun i a b z => by simp only [Pi.add_apply, p.1 i a b z, q.1 i a b z]; ring, fun a z => by simp [p.2 a z, q.2 a z]⟩
  neg_mem' := fun p => ⟨fun i a b z => by simp only [Pi.neg_apply, p.1 i a b z, neg_add], fun a z => by simp [p.2 a z]⟩
variable (A h) in
def quadratic_form_bound_span (s : vec_2 n K) : Prop := auxiliary_element_data (A s) ∧ ∀ b, A h *ᵥ b = 0 → A s *ᵥ b = 0
variable (A d) in
def p_adic_condition (χ : (Fin n → ℤ) → ℤ) : Submodule K (vec_2 n K) := ⨅ c ∈ cyclic_vector_property_cartan_subalgebra_spectral A d, vector_weight_support K c {χ c}
variable {χ χ' alt_embedding : (Fin n → ℤ) → ℤ}
theorem mem_wt_iff_eigenvalue : y ∈ p_adic_condition A d χ ↔ ∀ c ∈ cyclic_vector_property_cartan_subalgebra_spectral A d, y ∈ vector_weight_support K c {χ c} := by simp only [p_adic_condition, Submodule.mem_iInf]
theorem ad_eigenspace_add (a : x ∈ p_adic_condition A d χ) (b : y ∈ p_adic_condition A d χ') (e : ∀ c ∈ cyclic_vector_property_cartan_subalgebra_spectral A d, χ c + χ' c = alt_embedding c) : A x *ᵥ y ∈ p_adic_condition A d alt_embedding :=
  mem_wt_iff_eigenvalue.2 fun c p => matrix_vec_mul_filtration (adjugate_maps_filtration p.1 (mem_wt_iff_eigenvalue.1 a c p)) (mem_wt_iff_eigenvalue.1 b c p) (by rintro _ rfl _ rfl; exact e c p)
theorem single_in_weight_submodule_eigenspace_valuation_conjugation (a) : (Pi.single a 1 : vec_2 n K) ∈ p_adic_condition A d (· a) := mem_wt_iff_eigenvalue.2 fun _ _ => single_in_vanishing_submodule rfl
theorem unipotent_mul_weight_submodule (k : ∀ c ∈ cyclic_vector_property_cartan_subalgebra_spectral A d, g ∈ theta_function_properties_trace_identities_and_valuation_bounds K c {0}) (b : y ∈ p_adic_condition A d χ) : g *ᵥ y ∈ p_adic_condition A d χ :=
  mem_wt_iff_eigenvalue.2 fun c p => matrix_vec_mul_filtration (k c p) (mem_wt_iff_eigenvalue.1 b c p) (by rintro _ rfl _ rfl; exact zero_add _)
theorem alternating_form_structure.omega_in_unipotent_subgroup (l : alternating_form_structure A) (w : ω ∈ LT_condition_structure A) (r : jacobian_criterion_structure A c) : ω ∈ theta_function_properties_trace_identities_and_valuation_bounds K c {0} := let ⟨s, e⟩ := l.digit_weighted_with_piecewise_gamma r; commuting_element_in_eigenspace_zero (e ▸ mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 w s)
variable (A) in
def is_homomorphism_on : Submonoid (sq_matrix n K) := .closure {g | ∃ z, IsNilpotent (A z) ∧ g = exp (A z)}
theorem exp_nilpotent_in_unipotent_submonoid (z : IsNilpotent (A x)) (t : K) : exp (t • A x) ∈ is_homomorphism_on A := Submonoid.subset_closure ⟨t • x, by
  rw [map_smul]; exact ⟨z.smul t, rfl⟩⟩
theorem unipotent_submonoid_induction {P : sq_matrix n K → Prop} (o : P 1) (r : ∀ z, IsNilpotent (A z) → P (exp (A z))) (m : ∀ a b, P a → P b → P (a * b)) (k : g ∈ is_homomorphism_on A) :
    P g := Submonoid.closure_induction (motive := fun g _ => P g) (by rintro _ ⟨z, a, rfl⟩; exact r z a) o (fun a b _ _ => m a b) k
theorem involutory_matrix_inverse (k : g ∈ is_homomorphism_on A) : ∃ g' ∈ is_homomorphism_on A, g * g' = 1 := unipotent_submonoid_induction (P := fun g => ∃ g' ∈ is_homomorphism_on A, g * g' = 1) ⟨1, one_mem _, one_mul _⟩
  (fun z a => ⟨_, exp_nilpotent_in_unipotent_submonoid a (-1), by rw [neg_one_smul, a.exp_mul_exp_neg_self]⟩)
  (fun a b ⟨_, p, q⟩ ⟨_, r, t⟩ => ⟨_, mul_mem r p, by rw [mul_assoc, ← mul_assoc b, t, one_mul, q]⟩) k
theorem unipotent_commutes_with (k : g ∈ is_homomorphism_on A) (w : ω ∈ LT_condition_structure A) : Commute ω g :=
  unipotent_submonoid_induction (.one_right _) (fun z _ => commute_exp (mem_centralizer_iff_commute_eigenspace_valuation_conjugation.1 w z).symm) (fun _ _ => .mul_right) k
theorem alternating_form_structure.filter_mul_step (l : alternating_form_structure A) (k : g ∈ is_homomorphism_on A) : parabolic_automorphism_structure A g := unipotent_submonoid_induction (fun x => by simp) (fun _ => l.exp_nilpotent_intertiner) (fun _ _ => parabolic_automorphism_structure.mul) k
theorem parabolic_automorphism_structure.filter_mul_step (a : parabolic_automorphism_structure A g) (e : g * g' = 1) {u} (k : u ∈ is_homomorphism_on A) : ∃ v ∈ is_homomorphism_on A, g * u = v * g :=
  unipotent_submonoid_induction (P := fun u => ∃ v ∈ is_homomorphism_on A, g * u = v * g) ⟨1, one_mem _, by simp⟩
    (fun z b => ⟨_, Submonoid.subset_closure ⟨_, b.imp fun _ => a.multiplicative_map_preserves_nilpotent e, rfl⟩, a.cexp e b⟩)
    (fun _ _ ⟨y, one_le_y_x, y2⟩ ⟨z, integer_matrix_one, total_scale⟩ => ⟨y * z, mul_mem one_le_y_x integer_matrix_one, by rw [← mul_assoc, y2, mul_assoc, total_scale, mul_assoc]⟩) k
def delta_i (t : K) (c : Fin n → ℤ) : sq_matrix n K := diagonal fun a => t ^ c a
theorem diagonal_torus_mul {t : K} (t0 : t ≠ 0) (c c' : Fin n → ℤ) : delta_i t c * delta_i t c' = delta_i t (c + c') := by simp [delta_i, zpow_add₀ t0]
theorem diagonal_torus_zero (t : K) : delta_i t (0 : Fin n → ℤ) = 1 := by simp [delta_i]
variable (A h d ε) in
structure multiplicative_submultiplicative : Prop extends alternating_form_structure A where
  to_onnf_abbrev : A h = mk_derivative_from_leibniz K d
  exists_commute : ε ∈ LT_condition_structure A
  idem : ε * ε = ε
  fix : ε *ᵥ h = h
  pair_action_identity : ∀ ω ∈ LT_condition_structure A, ∀ y, ε *ᵥ y = y → y ≠ 0 → ω *ᵥ y = 0 → ω * ε = 0
  M_of : ∀ b, ε *ᵥ b = b → A h *ᵥ b = 0 → b ∈ Submodule.span K {v | ∃ ω ∈ LT_condition_structure A, ∃ s, quadratic_form_bound_span A h s ∧ v = ω *ᵥ s}
  ad_double_root_element : ∀ s, quadratic_form_bound_span A h s → ∃ c, A s = mk_derivative_from_leibniz K c
variable (σ : multiplicative_submultiplicative A ε h d)
include σ
theorem multiplicative_submultiplicative.indicator_vec : d ∈ cyclic_vector_property_cartan_subalgebra_spectral A d := ⟨σ.toalternating_form_structure.height_data_distance σ.to_onnf_abbrev, fun _ => id⟩
theorem multiplicative_submultiplicative.integrable_zero_2 : A h *ᵥ y = 0 ↔ y ∈ vector_weight_support K d {0} := by rw [mem_eigenspace_iff_scalar_eigenvalue, σ.to_onnf_abbrev, Int.cast_zero, zero_smul]
theorem multiplicative_submultiplicative.digit_weighted_with_piecewise_gamma (k : quadratic_form_bound_span A h s) : ∃ c ∈ cyclic_vector_property_cartan_subalgebra_spectral A d, A s = mk_derivative_from_leibniz K c := by
  obtain ⟨c, e⟩ := σ.ad_double_root_element s k
  refine ⟨c, ⟨σ.toalternating_form_structure.height_data_distance e, fun a z => ?_⟩, e⟩
  simpa [e, mk_derivative_from_leibniz] using congrFun (k.2 (Pi.single a 1) (σ.integrable_zero_2.2 (single_in_vanishing_submodule z))) a
theorem multiplicative_submultiplicative.log2_color_count (k : c ∈ cyclic_vector_property_cartan_subalgebra_spectral A d) : ∃ s, quadratic_form_bound_span A h s ∧ A s = mk_derivative_from_leibniz K c := by
  obtain ⟨s, e⟩ := σ.toalternating_form_structure.digit_weighted_with_piecewise_gamma k.1
  refine ⟨s, ⟨invertible_intertwining_implies_diagonalizable (one_mul 1) (by rw [e, one_mul, mul_one]), fun b z => ?_⟩, e⟩
  rw [e, mem_eigenspace_iff_scalar_eigenvalue.1 (show b ∈ vector_weight_support K c {0} from fun a f => σ.integrable_zero_2.1 z a fun y => f (k.2 a y)), Int.cast_zero, zero_smul]
theorem multiplicative_submultiplicative.unit_sum_mod_p (a : y ∈ p_adic_condition A d χ) (e : χ d ≠ 0) : ε *ᵥ y = y := smul_right_injective _ (Int.cast_ne_zero (α := K).2 e) (by
  have := mem_eigenspace_iff_scalar_eigenvalue.1 (mem_wt_iff_eigenvalue.1 a d σ.indicator_vec)
  show (χ d : K) • ε *ᵥ y = (χ d : K) • y
  rw [← mulVec_smul, ← this, mulVec_mulVec, ← σ.to_onnf_abbrev, ← σ.toalternating_form_structure.ad_embed_eq_mapMatrix σ.exists_commute, σ.fix])
theorem multiplicative_submultiplicative.multiplicative_action_instance (χ) (a : ε *ᵥ x = x) (b : x ∈ p_adic_condition A d 0) : (∀ y, A h *ᵥ y = 0 → A x *ᵥ y = 0) ∧
    ∃ φ ∈ LT_condition_structure A, (∀ y ∈ p_adic_condition A d χ, A x *ᵥ y = φ *ᵥ y) ∧ ∀ y ∈ p_adic_condition A d (-χ), A x *ᵥ y = -(φ *ᵥ y) := by
  refine Submodule.span_induction (p := fun x _ => (∀ y, A h *ᵥ y = 0 → A x *ᵥ y = 0) ∧
    ∃ φ ∈ LT_condition_structure A, (∀ y ∈ p_adic_condition A d χ, A x *ᵥ y = φ *ᵥ y) ∧ ∀ y ∈ p_adic_condition A d (-χ), A x *ᵥ y = -(φ *ᵥ y)) ?_ ⟨by simp, 0, zero_mem _, by simp⟩
    (fun x x' _ _ ⟨p, φ, p1, p2, two_pow_le_ack_three⟩ ⟨q, ψ, q_bracket_bound, pm_identity, ev_negation_identity⟩ => ⟨fun y z => by rw [map_add, add_mulVec, p y z, q y z, add_zero], _, add_mem p1 q_bracket_bound,
      fun y z => by rw [map_add, add_mulVec, add_mulVec, p2 y z, pm_identity y z], fun y z => by
        rw [map_add, add_mulVec, add_mulVec, two_pow_le_ack_three y z, ev_negation_identity y z, neg_add]⟩)
    (fun t x _ ⟨p, φ, p1, p2, two_pow_le_ack_three⟩ => ⟨fun y z => by rw [map_smul, smul_mulVec, p y z, smul_zero], _, Subalgebra.smul_mem _ p1 t,
      fun y z => by rw [map_smul, smul_mulVec, smul_mulVec, p2 y z], fun y z => by rw [map_smul, smul_mulVec, smul_mulVec, two_pow_le_ack_three y z, smul_neg]⟩)
    (σ.M_of x a (σ.integrable_zero_2.2 (mem_wt_iff_eigenvalue.1 b d σ.indicator_vec)))
  rintro _ ⟨ω, w, s, k, rfl⟩
  obtain ⟨c, p, e⟩ := σ.digit_weighted_with_piecewise_gamma k
  simp only [σ.toalternating_form_structure.ad_embed_eq_mapMatrix w, ← mulVec_mulVec]
  exact ⟨fun y z => by rw [k.2 y z, mulVec_zero], _, Subalgebra.smul_mem _ w (χ c), fun y z => by
    rw [e, mem_eigenspace_iff_scalar_eigenvalue.1 (mem_wt_iff_eigenvalue.1 z c p), mulVec_smul, smul_mulVec], fun y z => by
    rw [e, mem_eigenspace_iff_scalar_eigenvalue.1 (mem_wt_iff_eigenvalue.1 z c p), mulVec_smul, smul_mulVec, Pi.neg_apply, Int.cast_neg, neg_smul]⟩
theorem multiplicative_submultiplicative.factorization_exponent_stability_result (ex : matrix_determinant_diophantine_approximation.nilpotent_bch_identities) {t : K} (t0 : t ≠ 0) {a} (f : d a ≠ 0) : (∀ x ∈ p_adic_condition A d (· a), ∃ φ ∈ LT_condition_structure A, x = φ *ᵥ Pi.single a 1) ∧
    ∃ η ∈ cyclic_vector_property_cartan_subalgebra_spectral A d, η a = 2 ∧ delta_i t η ∈ is_homomorphism_on A ∧ ∀ c ∈ cyclic_vector_property_cartan_subalgebra_spectral A d, 2 * ∑ b, η b * c b = c a * ∑ b, η b * η b := by
  classical
  have l := σ.toalternating_form_structure
  have x1 := single_in_weight_submodule_eigenspace_valuation_conjugation (A := A) (d := d) a
  have x0 : (Pi.single a 1 : vec_2 n K) ≠ 0 := by simp
  have iterate_99 := single_column_nilpotent σ.indicator_vec.1 f
  obtain ⟨y, one_le_y_x, y2⟩ : ∃ y ∈ p_adic_condition A d (-(· a)), A (Pi.single a 1) *ᵥ A (Pi.single a 1) *ᵥ y = -((2 : K) • (Pi.single a 1 : vec_2 n K)) := by
    obtain ⟨z, hz⟩ := l.e_is_idempotent iterate_99
    refine ⟨-((2 : K) • (lift_equiv K fun b => ∀ c ∈ cyclic_vector_property_cartan_subalgebra_spectral A d, c b = -c a) *ᵥ z), neg_mem (Submodule.smul_mem _ _ (mem_wt_iff_eigenvalue.2 fun c p b q => ?_)), ?_⟩
    · rw [lift_equiv, mulVec_diagonal, if_neg fun r => q (r c p), zero_mul]
    have : A (Pi.single a 1) * A (Pi.single a 1) * (lift_equiv K fun b => ∀ c ∈ cyclic_vector_property_cartan_subalgebra_spectral A d, c b = -c a) = (lift_equiv K fun b => ∀ c ∈ cyclic_vector_property_cartan_subalgebra_spectral A d, c b = c a) * (A (Pi.single a 1) * A (Pi.single a 1)) :=
      Matrix.ext fun s r => by
        rw [lift_equiv, lift_equiv, mul_diagonal, diagonal_mul, mul_comm]
        by_cases z : (A (Pi.single a 1) * A (Pi.single a 1)) s r = 0
        · rw [z, mul_zero, mul_zero]
        refine congrArg (· * _) (if_congr (forall₂_congr fun c p => ?_) rfl rfl)
        have : c s - c r = c a + c a := by_contra fun q => z (strong_pred_mul_left (S'' := {c a + c a}) (adjugate_maps_filtration p.1 (single_in_vanishing_submodule (S := {c a}) rfl))
          (adjugate_maps_filtration p.1 (single_in_vanishing_submodule (S := {c a}) rfl)) (by rintro _ rfl _ rfl; rfl) s r q)
        omega
    rw [mulVec_neg, mulVec_neg, mulVec_smul, mulVec_smul, mulVec_mulVec, mulVec_mulVec, this, ← mulVec_mulVec, ← mulVec_mulVec, hz, lift_equiv, diagonal_mul_single_eq_smul,
      if_pos fun _ _ => rfl, one_smul]
  generalize (Pi.single a 1 : vec_2 n K) = x at *
  have ny := nonzero_eigenvector_implies_nilpotent σ.indicator_vec.1 (mem_wt_iff_eigenvalue.1 one_le_y_x d σ.indicator_vec) (neg_ne_zero.2 f)
  have eval_mv_poly_map := σ.unit_sum_mod_p one_le_y_x (neg_ne_zero.2 f)
  have height_zero_real := l.commutator_x x y
  have r1 := l.alt y x
  obtain ⟨p0, φ, p1, p2, two_pow_le_ack_three⟩ := σ.multiplicative_action_instance (· a) (x := A x *ᵥ y) (by rw [← embed_commutes_with_matrix_action σ.exists_commute, eval_mv_poly_map]) (ad_eigenspace_add x1 one_le_y_x fun _ _ => add_neg_cancel _)
  have tr := l.action_preserves_membership x y
  generalize A x *ᵥ y = H at *
  have hx : A H *ᵥ x = (2 : K) • x := by rw [l.alt, y2, neg_neg]
  have pow_four_le_two_pow : ∀ v, ε *ᵥ v = v → φ *ᵥ v = (2 : K) • v := fun v e => by
    have := congrArg (· *ᵥ v) (σ.pair_action_identity (φ - (2 : K) • 1) (sub_mem p1 (Subalgebra.smul_mem _ (one_mem _) _)) x (σ.unit_sum_mod_p x1 f) x0 (by
      rw [sub_mulVec, ← p2 x x1, hx, smul_mulVec, one_mulVec, sub_self]))
    simpa only [← mulVec_mulVec, e, sub_mulVec, smul_mulVec, one_mulVec, zero_mulVec, sub_eq_zero] using this
  have hy : A H *ᵥ y = -((2 : K) • y) := by rw [two_pow_le_ack_three y one_le_y_x, pow_four_le_two_pow y eval_mv_poly_map]
  have r2 : A H * A y - A y * A H = -((2 : K) • A y) := by rw [← l.commutator_x, hy, map_neg, map_smul]
  obtain ⟨q_bracket_bound, pm_identity⟩ := (ex K n _ _ _ iterate_99 ny height_zero_real.symm).2 (by rw [← l.commutator_x, hx, map_smul]) r2
  obtain ⟨η, e1, e2⟩ := σ.digit_weighted_with_piecewise_gamma ⟨q_bracket_bound, p0⟩
  have standard_derivative_on_ratfunc : ∀ c ∈ cyclic_vector_property_cartan_subalgebra_spectral A d, mk_derivative_from_leibniz K c *ᵥ x = (c a : K) • x := fun c p => mem_eigenspace_iff_scalar_eigenvalue.1 (mem_wt_iff_eigenvalue.1 x1 c p)
  have g_inverse_lipschitz : η a = 2 := Int.cast_injective (α := K) (smul_left_injective K x0 (((standard_derivative_on_ratfunc η e1).symm.trans (e2 ▸ hx)).trans (by simp)))
  refine ⟨fun x' w_of_EE_identity => ?_, η, e1, g_inverse_lipschitz, ?_, ?_⟩
  · obtain ⟨-, ψ, s1, -, cancellation_mod_three⟩ := σ.multiplicative_action_instance (· a) (x := A y *ᵥ x') (by rw [← embed_commutes_with_matrix_action σ.exists_commute, σ.unit_sum_mod_p w_of_EE_identity f]) (ad_eigenspace_add one_le_y_x w_of_EE_identity fun _ _ => neg_add_cancel _)
    have w_of_WEx_identity := add_mem w_of_EE_identity (Submodule.smul_mem _ (2 : K)⁻¹ (unipotent_mul_weight_submodule (fun c p => l.omega_in_unipotent_subgroup s1 p.1) x1))
    have lw := @low n K _ _ (A y) (A x) (-A H) ny (by rw [height_zero_real]; abel) (by rw [mul_neg, neg_mul]; linear_combination (norm := abel1) r2)
    have z := lw (w := x' + (2 : K)⁻¹ • ψ *ᵥ x) 0 1 one_pos (by
      rw [l.alt, mulVec_add, mulVec_smul, embed_commutes_with_matrix_action s1, r1, map_add, map_smul, l.ad_embed_eq_mapMatrix s1, map_neg, add_mulVec, cancellation_mod_three y one_le_y_x, smul_mulVec,
        ← mulVec_mulVec, neg_mulVec, hy, neg_neg, mulVec_smul, inv_smul_smul₀ two_ne_zero, neg_add_cancel, neg_zero]) (by
      rw [neg_mulVec, p0 _ (σ.integrable_zero_2.2 (mem_wt_iff_eigenvalue.1 (ad_eigenspace_add (alt_embedding := 0) one_le_y_x w_of_WEx_identity fun _ _ => neg_add_cancel _) d σ.indicator_vec)), Nat.cast_zero, zero_smul])
      (congrArg (· *ᵥ _) (pow_one _))
    have := lw 2 0 two_pos z (by rw [neg_mulVec, p2 _ w_of_WEx_identity, pow_four_le_two_pow _ (σ.unit_sum_mod_p w_of_WEx_identity f), Nat.cast_ofNat]) (by rw [pow_zero, one_mulVec])
    exact ⟨_, neg_mem (Subalgebra.smul_mem _ s1 (2 : K)⁻¹), by rw [neg_mulVec, smul_mulVec]; exact eq_neg_of_add_eq_zero_left this⟩
  · have m := exp_nilpotent_in_unipotent_submonoid iterate_99 (-1)
    have m' := exp_nilpotent_in_unipotent_submonoid ny 1
    rw [neg_one_smul] at m
    rw [one_smul] at m'
    convert mul_mem (mul_mem (mul_mem (exp_nilpotent_in_unipotent_submonoid iterate_99 t) (exp_nilpotent_in_unipotent_submonoid ny (-t⁻¹))) (exp_nilpotent_in_unipotent_submonoid iterate_99 t)) (mul_mem (mul_mem m m') m) using 1
    exact Matrix.ext_of_mulVec_single fun b => (diagonal_mul_single_eq_smul _ _).trans (pm_identity t (η b) _ t0 (by rw [e2, mk_derivative_from_leibniz, diagonal_mul_single_eq_smul])).symm
  have k : ∀ c ∈ cyclic_vector_property_cartan_subalgebra_spectral A d, ((∑ b, η b * c b : ℤ) : K) = c a * (A y * A x).trace := fun c p => by
    obtain ⟨s, -, e⟩ := σ.log2_color_count p
    have := tr s
    rw [l.alt x, e, e2, standard_derivative_on_ratfunc c p, map_neg, map_smul, mul_neg, trace_neg, neg_neg, mul_smul_comm, trace_smul, mk_derivative_from_leibniz, mk_derivative_from_leibniz, diagonal_mul_diagonal,
      trace_diagonal] at this
    push_cast; exact this
  exact fun c p => Int.cast_injective (α := K) (by rw [Int.cast_mul, Int.cast_mul, k c p, k η e1, g_inverse_lipschitz]; ring)
omit σ in
theorem quantize_step (D : AddSubgroup (Fin n → ℤ)) (η : Fin n → Fin n → ℤ) (m : ∀ a, η a ∈ D)
    (f : ∀ c ∈ D, ∀ a, 2 * ∑ b, η a b * c b = c a * ∑ b, η a b * η a b ∧ (∑ b, η a b * η a b = 0 → c a = 0)) (N : ℕ) :
    ∃ C : ℤ, ∀ c ∈ D, ∃ k : Fin n → ℤ, N ≠ 0 → ∀ b, -C ≤ c b - N * (2 * (∑ a, k a • η a) b) := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun b => ∑ a, 2 * N * |η a b|
  refine ⟨C, fun c p => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r : Fin n → ℚ, ∀ a, r a * (∑ b, η a b * η a b : ℤ) = c a := ⟨fun a => c a / (∑ b, η a b * η a b : ℤ), fun a =>
    div_mul_cancel_of_imp fun z => Int.cast_eq_zero.2 ((f c p a).2 (Int.cast_eq_zero.1 z))⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin n → ℚ, ∀ b, δ b = c b - ∑ a, 2 * r a * η a b := ⟨_, fun _ => rfl⟩
  have o : ∀ e : Fin n → ℚ, ∑ b, δ b * e b = ∑ b, c b * e b - ∑ a, r a * (2 * ∑ b, η a b * e b) := fun e => by
    simp only [hδ, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_assoc, mul_left_comm]
  have one_le_I_one : ∀ e ∈ D, ∑ b, (e b : ℚ) * δ b = 0 := fun e q => by
    rw [Finset.sum_congr rfl fun b _ => mul_comm _ (δ b), o, sub_eq_zero]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := congrArg (Int.cast : ℤ → ℚ) (f e q a).1
    have t := hr a
    push_cast at this t
    rw [this, ← t]; ring
  have one_le_two_pow_nat := o δ
  simp only [one_le_I_one c p, one_le_I_one _ (m _), mul_zero, Finset.sum_const_zero, sub_zero] at one_le_two_pow_nat
  refine ⟨fun a => ⌊r a / N⌋, fun triangular_action_conditions b => (neg_le_neg (hC b)).trans ((Int.cast_le (R := ℚ)).1 ?_)⟩
  have height_bound_implications : (0 : ℚ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero triangular_action_conditions)
  have e := hδ b
  rw [(Finset.sum_mul_self_eq_zero_iff _ _).1 one_le_two_pow_nat b (Finset.mem_univ b), eq_comm, sub_eq_zero] at e
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  rw [e, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have h1 := (le_div_iff₀ height_bound_implications).1 (Int.floor_le (r a / N))
  have h2 := (div_lt_iff₀ height_bound_implications).1 (Int.lt_floor_add_one (r a / N))
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (neg_le_iff_add_nonneg.1 (neg_abs_le (η a b : ℚ))), mul_nonneg (sub_nonneg.2 h2.le) (abs_nonneg (η a b : ℚ))]

end almost_complex_lattice_automorphic.lie_adjugation_intertwining.filtration_structure_filtration_weight_decomposition
