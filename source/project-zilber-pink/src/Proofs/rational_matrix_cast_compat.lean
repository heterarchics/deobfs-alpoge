import Proofs.analytic_chart_polynomial_data
import Proofs.algebraic_group_decomposition
import Proofs.adjoint_trace_form

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.group_action_analytic_solution
open Matrix Complex matrix_quadratic_form_bounds.good_uniformization_hypotheses theta_series_lie_algebra.good_uniformization_hypotheses almost_complex_lattice_automorphic.L

namespace rational_cast_linear_maps
variable {n : ℕ} {L : structure_alt_jac n}

theorem toR_mem_span_toR {U : nat_le_mul_class n} {x : vec_2 n ℝ} (h : ∀ f : ℝ →ₗ[ℚ] ℚ, (fun i => f (x i)) ∈ U) : x ∈ real_span_lie U := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  have : x = ∑ j ∈ Finset.univ.biUnion fun i => (b.repr (x i)).support, b j • int_to_rat_coe fun i => b.coord j (x i) :=
    funext fun i => by
      conv_lhs => rw [← b.linearCombination_repr (x i), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun i => (b.repr (x i)).support) (Finset.mem_univ i)) _ (by simp)]
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => (Rat.smul_def _ _).trans (mul_comm _ _)
  rw [this]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h _, rfl⟩)

def mod_p_map (K : Type) [Field K] [CharZero K] : sq_matrix n ℚ →+* sq_matrix n K := (Rat.castHom K).mapMatrix
section
variable {K : Type} [Field K] [CharZero K]
theorem matrix_int_cast_compat (A : sq_matrix n ℤ) : mod_p_map K (A.map Int.cast) = A.map Int.cast := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem matrix_rat_cast_smul_compat (t : ℚ) (A : sq_matrix n ℚ) : mod_p_map K (t • A) = (t : K) • mod_p_map K A := Matrix.ext fun _ _ => Rat.cast_mul _ _
theorem matrix_rat_cast_ad_compat (x : vec_2 n ℚ) : mod_p_map K (ad L ℚ x) = ad L K fun i => (x i : K) := by
  simp only [ad, map_sum, matrix_rat_cast_smul_compat, matrix_int_cast_compat]
end
theorem generating_mul (f : ℝ →ₗ[ℚ] ℚ) (t : ℝ) (a : ℚ) : f (a * t) = a * f t := by
  rw [← Rat.smul_def, map_smul, smul_eq_mul]
theorem linear_map_matrix_mul_commute (f : ℝ →ₗ[ℚ] ℚ) (A : sq_matrix n ℚ) (y : vec_2 n ℝ) : (fun i => f ((mod_p_map ℝ A *ᵥ y) i)) = A *ᵥ fun i => f (y i) :=
  funext fun i => (map_sum f _ Finset.univ).trans (Finset.sum_congr rfl fun j _ => generating_mul f (y j) (A i j))
theorem linear_map_matrix_cast_scalar (f : ℝ →ₗ[ℚ] ℚ) (t : ℝ) (A : sq_matrix n ℚ) : f.mapMatrix (t • mod_p_map ℝ A) = f t • A :=
  Matrix.ext fun i j => (congrArg f (mul_comm t (A i j))).trans ((generating_mul f t _).trans (mul_comm _ _))

theorem existence_of_closure_under_conditions (field_descent_valuation_3 : F.field_descent_valuation) (D : data_bundle_almost_complex_lattice_automorphic) {B : Set (vec_2 D.n ℝ)} {Γ : Set (gl_int D.n)} {ι : Type} (π : ι → gl_int D.n)
    (h0 : B.Nonempty) (h1 : B ⊆ D.X) (h2 : ∀ γ ∈ Γ, preserves_structure D.L D.y₀ γ ∧ (∀ δ ∈ Γ, γ * δ ∈ Γ) ∧ ∀ y ∈ B, multiplicative_action_instance γ y ∈ B)
    (h3 : ∀ y ∈ B, ∀ y' ∈ B, ∃ (s : Finset ι) (c : ι → ℝ), (∀ i ∈ s, π i ∈ Γ) ∧ ∀ b,
      ad D.L ℝ (y - y') * b - b * ad D.L ℝ (y - y') = ∑ i ∈ s, c i • (int_to_real_matrix_map (π i).1 * b * int_to_real_matrix_map (π i)⁻¹.1 - b)) :
    ∃ U, spanning_communicator_condition D B Γ U := by
  let matrix_conjugate : gl_int D.n → Module.End ℚ (sq_matrix D.n ℚ) := fun γ => LinearMap.mulLeftRight ℚ (gl_int_to_matrix_R ℚ γ, gl_int_to_matrix_R ℚ γ⁻¹)
  let T : vec_2 D.n ℚ →ₗ[ℚ] Module.End ℚ (sq_matrix D.n ℚ) := (LinearMap.mul ℚ _ - (LinearMap.mul ℚ _).flip) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie D.L ℚ
  have hT : ∀ x b, T x b = ad D.L ℚ x * b - b * ad D.L ℚ x := fun _ _ => rfl
  have hc : ∀ γ b, (matrix_conjugate γ - 1) b = gl_int_to_matrix_R ℚ γ * b * gl_int_to_matrix_R ℚ γ⁻¹ - b := fun _ _ => rfl
  have c1 : ∀ γ δ, matrix_conjugate (γ * δ) = matrix_conjugate γ * matrix_conjugate δ := fun γ δ => LinearMap.ext fun b => by
    show gl_int_to_matrix_R ℚ (γ * δ) * b * gl_int_to_matrix_R ℚ (γ * δ)⁻¹ = gl_int_to_matrix_R ℚ γ * (gl_int_to_matrix_R ℚ δ * b * gl_int_to_matrix_R ℚ δ⁻¹) * gl_int_to_matrix_R ℚ γ⁻¹
    simp only [_root_.mul_inv_rev, gl_int_to_matrix_R_mul, mul_assoc]
  obtain ⟨𝒜, hA⟩ : ∃ 𝒜, 𝒜 = Submodule.span ℚ ((fun γ => matrix_conjugate γ - 1) '' Γ) := ⟨_, rfl⟩
  have a0 : ∀ γ ∈ Γ, matrix_conjugate γ - 1 ∈ 𝒜 := fun γ h => hA ▸ Submodule.subset_span ⟨γ, h, rfl⟩
  have a1 : 𝒜 * 𝒜 ≤ 𝒜 := by
    conv_lhs => rw [hA, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨γ, hγ, rfl⟩, _, ⟨δ, hδ, rfl⟩, rfl⟩
    have := sub_mem (sub_mem (a0 _ ((h2 γ hγ).2.1 δ hδ)) (a0 γ hγ)) (a0 δ hδ)
    rw [c1, show matrix_conjugate γ * matrix_conjugate δ - 1 - (matrix_conjugate γ - 1) - (matrix_conjugate δ - 1) = (matrix_conjugate γ - 1) * (matrix_conjugate δ - 1) by noncomm_ring] at this
    exact this
  have v1 : ∀ y ∈ B, ∀ y' ∈ B, ∀ f : ℝ →ₗ[ℚ] ℚ, (fun i => f ((y - y') i)) ∈ 𝒜.comap T := fun y hy y' hy' f => by
    obtain ⟨s, c, bound_iterated, k_leq_R_bound⟩ := h3 y hy y' hy'
    have : T (fun i => f ((y - y') i)) = ∑ i ∈ s, f (c i) • (matrix_conjugate (π i) - 1) := LinearMap.ext fun b => by
      have e := congrArg f.mapMatrix (k_leq_R_bound (mod_p_map ℝ b))
      simp only [ad, int_to_real_matrix_map, ← matrix_int_cast_compat (K := ℝ), Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← map_mul,
        smul_sub, map_sub f.mapMatrix, map_sum, linear_map_matrix_cast_scalar] at e
      simp only [hT, LinearMap.sum_apply, LinearMap.smul_apply, hc, ad, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
        mul_smul_comm]
      simp only [smul_sub]
      exact e
    rw [Submodule.mem_comap, this]
    exact sum_mem fun i hi => 𝒜.smul_mem _ (a0 _ (bound_iterated i hi))
  obtain ⟨y, hy⟩ := h0
  obtain ⟨U, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := (field_descent_valuation_3 D (𝒜.comap T) y).1 ⟨h1 hy, fun x hx x' hx' => by
    rw [Submodule.mem_comap, show T (ad D.L ℚ x *ᵥ x') = T x * T x' - T x' * T x from LinearMap.ext fun b => by
      simp only [LinearMap.sub_apply, Module.End.mul_apply, hT, ad_antisymmetry_lie_algebra_adjoint_properties]
      noncomm_ring]
    exact sub_mem (a1 (Submodule.mul_mem_mul hx hx')) (a1 (Submodule.mul_mem_mul hx' hx)), fun x hx => by
    rw [ad_antisymmetric_simultaneous_diagonalization_lie]
    refine neg_mem (toR_mem_span_toR fun f => ?_)
    rw [show ad D.L ℝ (int_to_rat_coe x) = _ from (matrix_rat_cast_ad_compat x).symm, linear_map_matrix_mul_commute]
    obtain ⟨w, bound_iterated, k_leq_R_bound⟩ := (hA.le.trans (Submodule.span_le.2 (by
      rintro _ ⟨γ, hγ, rfl⟩
      refine ⟨_, v1 _ ((h2 γ hγ).2.2 y hy) y hy f, ?_⟩
      have e := linear_map_matrix_mul_commute f (gl_int_to_matrix_R ℚ γ) y
      rw [show mod_p_map ℝ (gl_int_to_matrix_R ℚ γ) *ᵥ y = multiplicative_action_instance γ y from congrArg (· *ᵥ y) (matrix_int_cast_compat _)] at e
      show ad D.L ℚ _ = gl_int_to_matrix_R ℚ γ * _ * gl_int_to_matrix_R ℚ γ⁻¹ - ad D.L ℚ _
      rw [← ad_conjugation_by_int (h2 γ hγ).1, ← ad_subtractive_simultaneous_diagonalization_lie, ← e]
      exact congrArg _ (funext fun i => map_sub f _ _))) : 𝒜 ≤ ((𝒜.comap T).map (ad_linear_map_simultaneous_diagonalization_lie D.L ℚ)).comap
        (LinearMap.applyₗ (ad D.L ℚ fun i => f (y i)))) hx
    exact ad_L_injective_char_zero D.mem (k_leq_R_bound.trans ((hT x _).trans (ad_antisymmetry_lie_algebra_adjoint_properties x _).symm)) ▸ bound_iterated⟩
  have w_of_EE_identity : B ⊆ D.shifted_set U y := fun x hx => triple_product_of_t_minus_one_is_zero.ge ⟨h1 hx, toR_mem_span_toR (v1 x hx y hy)⟩
  refine ⟨U, fun x hx => ⟨((field_descent_valuation_3 D U y).2 double_submodule_via_product).1 x (w_of_EE_identity hx), fun x' hx' =>
    ⟨h1 hx', sub_sub_sub_cancel_right x' x y ▸ sub_mem (w_of_EE_identity hx').2 (w_of_EE_identity hx).2⟩⟩, fun x hx => ?_⟩
  obtain ⟨m, c, t, ht⟩ := Submodule.mem_span_set'.1 (hA.le (u1 hx))
  choose γ g1 g2 using fun i => (t i).2
  refine ⟨m, c, γ, g1, fun b => ?_⟩
  rw [← hT, ← ht, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [← g2]; rfl

theorem shift_deriv {R : Type} [CommRing R] (y u w : vec_2 n R) :
    ad L R y *ᵥ ad L R u *ᵥ w = ad L R (ad L R y *ᵥ u) *ᵥ w + ad L R u *ᵥ ad L R y *ᵥ w := by
  rw [ad_antisymmetry_lie_algebra_adjoint_properties, sub_mulVec, mulVec_mulVec, mulVec_mulVec, sub_add_cancel]

theorem complex_structure_commutator (D : data_bundle_almost_complex_lattice_automorphic) {y : vec_2 D.n ℝ} (h : y ∈ special_mu_set D.L) (u : vec_2 D.n ℂ) : D.filter_add_step y *ᵥ u = u ↔ D.embed_right_real y *ᵥ u = I • u := by
  have h3 : D.embed_right_real y ^ 3 = -D.embed_right_real y := ad_left_cubed_is_neg_self h
  rw [data_bundle_almost_complex_lattice_automorphic.filter_add_step]
  generalize D.embed_right_real y = A at h3
  constructor
  · intro e
    have : A * -((2 : ℂ)⁻¹ • (I • A + A ^ 2)) = I • -((2 : ℂ)⁻¹ • (I • A + A ^ 2)) := by
      rw [mul_neg, mul_smul_comm, mul_add, mul_smul_comm, ← pow_succ', h3, ← sq, smul_neg, smul_comm I, smul_add I,
        smul_smul I, I_mul_I, neg_one_smul, add_comm]
    rw [← e, mulVec_mulVec, this, smul_mulVec]
  · intro e
    rw [neg_mulVec, smul_mulVec, add_mulVec, smul_mulVec, sq, ← mulVec_mulVec, e, mulVec_smul, e, smul_smul I, I_mul_I]
    module

theorem injective_eventually (D : data_bundle_almost_complex_lattice_automorphic) {y z : vec_2 D.n ℝ} {ξ : vec_2 D.n ℂ} {T' : sq_matrix D.n ℂ} (h1 : parabolic_automorphism_structure D.L (D.e2 ξ)) (h2 : D.structure_morphism_data ξ D.y₀ y)
    (h3 : T' * D.e2 ξ = 1) (hz : z ∈ D.pp y)
    (h : (1 - D.filter_add_step D.y₀) * T' * ad D.L ℂ (unit_conjugate z) * D.e2 ξ * D.filter_add_step D.y₀ = 0) : z = 0 := by
  have hy : y ∈ special_mu_set D.L := connectedComponentIn_subset _ _ h2.1
  have w_of_EE_identity := (complex_structure_commutator D hy _).1 h2.2
  have abs_le_one_cases : D.embed_right_real y ^ 3 = -D.embed_right_real y := ad_left_cubed_is_neg_self hy
  generalize D.e2 ξ = T at *
  have h4 := mul_eq_one_comm.1 h3
  obtain ⟨w, hw⟩ : ∃ w, w = unit_conjugate y - T *ᵥ unit_conjugate D.y₀ := ⟨_, rfl⟩
  have t1 : T * D.embed_right_real D.y₀ * T' = D.embed_right_real y - ad D.L ℂ w := by
    rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, data_bundle_almost_complex_lattice_automorphic.embed_right_real, ← ad_subtractive_simultaneous_diagonalization_lie, hw, sub_sub_cancel, h1.ad_linear_expansion h4]
  rw [← hw] at w_of_EE_identity
  have integer_matrix_one : ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ z = -z := by
    obtain ⟨x, rfl⟩ := hz
    rw [mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, ← pow_three', hy.1, neg_mulVec]
  have combined_param : ∀ a b, ad D.L ℂ (unit_conjugate a) *ᵥ unit_conjugate b = unit_conjugate (ad D.L ℝ a *ᵥ b) := fun a b => by rw [ad_complex_lifts_real, mat_vec_mul_commutes_real_embedding]
  obtain ⟨u, hu⟩ : ∃ u, u = unit_conjugate z - I • unit_conjugate (ad D.L ℝ y *ᵥ z) := ⟨_, rfl⟩
  have u1 : D.embed_right_real y *ᵥ u = I • u := by
    rw [hu, mulVec_sub, mulVec_smul, data_bundle_almost_complex_lattice_automorphic.embed_right_real, combined_param, combined_param, integer_matrix_one, show unit_conjugate (-z) = -unit_conjugate z from funext fun _ => ofReal_neg _,
      smul_sub, smul_smul, I_mul_I]
    module
  have double_submodule_via_product : ad D.L ℂ w *ᵥ u = 0 := by
    have e : D.embed_right_real y *ᵥ ad D.L ℂ w *ᵥ u = (2 * I) • ad D.L ℂ w *ᵥ u := by
      refine (shift_deriv _ _ _).trans ?_
      rw [show ad D.L ℂ (unit_conjugate y) = D.embed_right_real y from rfl, w_of_EE_identity, u1, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul]
      module
    generalize ad D.L ℂ w *ᵥ u = s at e
    have e2 := congrArg (· *ᵥ s) abs_le_one_cases
    simp only [pow_three, ← mulVec_mulVec, e, mulVec_smul, neg_mulVec, smul_smul] at e2
    rw [← neg_smul, ← sub_eq_zero, ← sub_smul,
      show 2 * I * (2 * I) * (2 * I) - -(2 * I) = -6 * I by linear_combination 8 * I * I_mul_I] at e2
    exact (smul_eq_zero.1 e2).resolve_left (by simp)
  have triple_product_of_t_minus_one_is_zero : D.filter_add_step D.y₀ *ᵥ T' *ᵥ u = T' *ᵥ u := (complex_structure_commutator D D.mem _).2 (by
    rw [← mulVec_smul, ← u1, ← sub_zero (D.embed_right_real y *ᵥ u), ← double_submodule_via_product, ← sub_mulVec, ← t1, mulVec_mulVec, mulVec_mulVec,
      ← mul_assoc, ← mul_assoc, h3, one_mul])
  have u4 := congrArg (· *ᵥ T' *ᵥ u) h
  simp only [← mulVec_mulVec, triple_product_of_t_minus_one_is_zero, zero_mulVec] at u4
  rw [mulVec_mulVec u T, h4, one_mulVec, sub_mulVec, one_mulVec, sub_eq_zero] at u4
  have h_snd_bound := congrArg (T *ᵥ ·) ((complex_structure_commutator D D.mem _).1 u4.symm)
  have matrix_right_inverse : ad D.L ℂ (unit_conjugate z) *ᵥ u = -I • unit_conjugate (ad D.L ℝ z *ᵥ ad D.L ℝ y *ᵥ z) := by
    rw [hu, mulVec_sub, ad_self_zero, mulVec_smul, combined_param, zero_sub, neg_smul]
  have matrix_left_inverse : D.embed_right_real y *ᵥ ad D.L ℂ (unit_conjugate z) *ᵥ u = 0 := by
    rw [matrix_right_inverse, mulVec_smul, data_bundle_almost_complex_lattice_automorphic.embed_right_real, combined_param, shift_deriv, ad_self_zero, integer_matrix_one, mulVec_neg, ad_self_zero, neg_zero, add_zero]
    exact smul_eq_zero_of_right _ (funext fun _ => ofReal_zero)
  generalize ad D.L ℂ (unit_conjugate z) *ᵥ u = k at h_snd_bound matrix_right_inverse matrix_left_inverse
  simp only [mulVec_smul, mulVec_mulVec, h4, ← mul_assoc, t1, one_mulVec, sub_mulVec, matrix_left_inverse, zero_sub] at h_snd_bound
  have unit_shift_lemma := shift_deriv (L := D.L) (unit_conjugate y) w k
  rw [show ad D.L ℂ (unit_conjugate y) = D.embed_right_real y from rfl, w_of_EE_identity, matrix_left_inverse, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_zero, add_zero,
    neg_eq_iff_eq_neg.1 h_snd_bound, mulVec_neg, mulVec_smul, matrix_left_inverse, smul_zero, neg_zero, smul_neg, smul_smul, I_mul_I, neg_one_smul,
    neg_neg, matrix_right_inverse] at unit_shift_lemma
  have pair_four_eq_neg_2 : ad D.L ℝ z *ᵥ ad D.L ℝ y *ᵥ z = 0 := funext fun i =>
    ofReal_eq_zero.1 (congrFun ((smul_eq_zero.1 unit_shift_lemma.symm).resolve_left (by simp)) i)
  have K_difference_in_span : ad D.L ℝ y *ᵥ z = 0 := by
    by_contra h0
    have := hy.2.dotProduct_mulVec_pos h0
    rw [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, integer_matrix_one,
      mulVec_neg, show ∀ a : vec_2 D.n ℝ, a + (2 : ℝ) • -a = -a from fun a => by module, mulVec_neg, neg_neg] at this
    nth_rewrite 1 [ad_antisymmetric_simultaneous_diagonalization_lie] at this
    rw [neg_dotProduct, ad_skew_orthogonality, pair_four_eq_neg_2] at this
    simp at this
  rw [K_difference_in_span, mulVec_zero] at integer_matrix_one
  exact neg_eq_zero.1 integer_matrix_one.symm

theorem ad_mem_adjoin_range_ad (field_descent_valuation_3 : F.field_descent_valuation) (D : data_bundle_almost_complex_lattice_automorphic) {B : Set (vec_2 D.n ℝ)} {Γ : Set (gl_int D.n)} {U : nat_le_mul_class D.n} (h : spanning_communicator_condition D B Γ U) {y : vec_2 D.n ℝ}
    (hy : y ∈ B) {𝔥 : Submodule ℂ (sq_matrix D.n ℂ)} (h1 : submodule_is_closed_under_commutator 𝔥)
    (h2 : ∀ γ ∈ Γ, inner_derivation_mod 𝔥 fun b => γ.1.map Int.cast * b * γ⁻¹.1.map Int.cast) {z : vec_2 D.n ℝ} (hz : z ∈ real_span_lie U) :
    ad D.L ℂ (unit_conjugate z) ∈ 𝔥 := by
  have a1 : ∀ x ∈ U, ∀ b, (∀ a ∈ 𝔥, a * b - b * a ∈ 𝔥) → mod_p_map ℂ (ad D.L ℚ x) * b - b * mod_p_map ℂ (ad D.L ℚ x) ∈ 𝔥 := by
    intro x hx b hb
    obtain ⟨m, c, γ, g1, g2⟩ := h.span x hx
    have : mod_p_map ℂ (ad D.L ℚ x) * b - b * mod_p_map ℂ (ad D.L ℚ x) =
        ∑ i, (c i : ℂ) • ((γ i).1.map Int.cast * b * (γ i)⁻¹.1.map Int.cast - b) := by
      clear hb
      induction b using Matrix.induction_on' with
      | h_zero => simp
      | h_add a b ha hb =>
        simp only [mul_add, add_mul, add_sub_add_comm, smul_add, Finset.sum_add_distrib, ha, hb]
      | h_std_basis i j t =>
        have e := congrArg (fun M => t • mod_p_map ℂ M) (g2 (single i j 1))
        have e1 : t • mod_p_map ℂ (single i j 1) = single i j t := Matrix.ext fun k l => by
          simp [mod_p_map, single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
        simp only [map_sub, map_mul, map_sum, matrix_rat_cast_smul_compat, matrix_int_cast_compat] at e
        simp only [← e1, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_comm _ t, ← Finset.smul_sum]
        exact e
    rw [this]
    exact sum_mem fun i _ => 𝔥.smul_mem _ (h2 _ (g1 i) 𝔥 b h1 hb)
  have a2 : ∀ x ∈ D.shift_deriv U, mod_p_map ℂ (ad D.L ℚ x) ∈ 𝔥 := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      rw [ad_antisymmetry_lie_algebra_adjoint_properties, map_sub, map_mul, map_mul]
      exact a1 a ha _ fun s hs => neg_sub (mod_p_map ℂ (ad D.L ℚ b) * s) _ ▸ neg_mem (a1 b hb s fun t ht => h1 t ht s hs)
    | zero => rw [ad_zero_simultaneous_diagonalization_lie, map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [ad_additive_adjoint_structure_constants, map_add]; exact add_mem ha hb
    | smul t a _ ha => rw [ad_smul_linear_bilinear_symplectic_bounds, matrix_rat_cast_smul_compat]; exact 𝔥.smul_mem _ ha
  rw [((field_descent_valuation_3 D U y).2 (h.exists_intermediate_set y hy).1).2.1] at a2
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    rw [show unit_conjugate (int_to_rat_coe x) = fun i => (x i : ℂ) from funext fun _ => ofReal_ratCast _, ← matrix_rat_cast_ad_compat]
    exact a2 x hx
  | zero => rw [show unit_conjugate (0 : vec_2 D.n ℝ) = 0 from funext fun _ => ofReal_zero, ad_zero_simultaneous_diagonalization_lie]; exact zero_mem _
  | add a b _ _ ha hb =>
    rw [show unit_conjugate (a + b) = unit_conjugate a + unit_conjugate b from funext fun _ => ofReal_add _ _, ad_additive_adjoint_structure_constants]; exact add_mem ha hb
  | smul t a _ ha =>
    rw [show unit_conjugate (t • a) = (t : ℂ) • unit_conjugate a from funext fun _ => ofReal_mul _ _, ad_smul_linear_bilinear_symplectic_bounds]; exact 𝔥.smul_mem _ ha

theorem dimension_monotone_in_submodule (D : data_bundle_almost_complex_lattice_automorphic) (U : nat_le_mul_class D.n) (y : vec_2 D.n ℝ) (P Q : sq_matrix D.n ℂ) (E : Submodule ℂ (sq_matrix D.n ℂ))
    (h1 : ∀ z ∈ real_span_lie U, P * ad D.L ℂ (unit_conjugate z) * Q ∈ E) (h2 : ∀ z ∈ D.pp y, P * ad D.L ℂ (unit_conjugate z) * Q = 0 → z = 0) :
    D.product_height U y ≤ Module.finrank ℂ E := by
  let φ : ↥(real_span_lie U ⊓ D.pp y) →ₗ[ℝ] E := ⟨⟨fun z => ⟨_, h1 z z.2.1⟩, fun a b => Subtype.ext (by
    show P * ad D.L ℂ (unit_conjugate (a.1 + b.1)) * Q = _ + _
    rw [show unit_conjugate (a.1 + b.1) = unit_conjugate a.1 + unit_conjugate b.1 from funext fun _ => ofReal_add _ _, ad_additive_adjoint_structure_constants, mul_add, add_mul])⟩,
    fun t a => Subtype.ext (by
      show P * ad D.L ℂ (unit_conjugate (t • a.1)) * Q = t • (P * ad D.L ℂ (unit_conjugate a.1) * Q)
      rw [show unit_conjugate (t • a.1) = (t : ℂ) • unit_conjugate a.1 from funext fun _ => ofReal_mul _ _, ad_smul_linear_bilinear_symplectic_bounds, mul_smul_comm,
        smul_mul_assoc, Complex.coe_smul])⟩
  have := LinearMap.finrank_le_finrank_of_injective (f := φ) ((injective_iff_map_eq_zero φ).2 fun z hz =>
    Subtype.ext (h2 z z.2.2 (congrArg Subtype.val hz)))
  rw [finrank_real_of_complex] at this
  exact Nat.div_le_of_le_mul this
end rational_cast_linear_maps

open rational_cast_linear_maps in
theorem monomial_two_var (lv : F.theta_abelian_variety_heights) (field_descent_valuation_3 : F.field_descent_valuation) (kappa_additive : commutator_decomposition_condition) (specialized_chart_implication : pair_transition_existence) : analytic_selection_on_convex_set := by
  intro D c M a ρ auxiliary_element_data bounded_degree_condition_witness_weighted_valuation h₁ h₂ hg d e _ _ h S Γ hcov hconn
  obtain ⟨R, r1, r2⟩ := specialized_chart_implication D c M a ρ auxiliary_element_data bounded_degree_condition_witness_weighted_valuation h₁ h₂ hg
  have hX : ∀ x ∈ S, c.pt x.2.1 ∈ D.X := fun x hx => (c.bij.1 _ ((hcov.mem x hx).2 1 (one_mem _))).1
  refine existence_of_closure_under_conditions field_descent_valuation_3 D (fun γ : D.tag_of M => γ.1) (hconn.1.image _) (Set.image_subset_iff.2 hX) ?_ ?_
  · rintro _ ⟨γ, hγ, rfl⟩
    have h1 := (((lv D M).1 _).1 γ.2).1
    refine ⟨h1, ?_, ?_⟩
    · rintro _ ⟨δ, hδ, rfl⟩
      exact ⟨γ * δ, mul_mem hγ hδ, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, hcov.u_range_countable γ hγ x hx, (congrArg c.pt ((if_pos ((hcov.mem x hx).2 1 (one_mem _))).trans
        (hg.1 γ x.2.1).1)).trans (c.bij.2 _ (h1.2.le ⟨_, hX x hx, rfl⟩)).2.1⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩
    obtain ⟨s, t, bound_iterated, k_leq_R_bound⟩ := kappa_additive _ d e h S Γ hcov hconn _ R x hx x' hx'
    refine ⟨s, fun i => 2⁻¹ * t i, fun i hi => ⟨i, bound_iterated i hi, rfl⟩, fun b => ?_⟩
    have := congrArg ((2 : ℝ)⁻¹ • ·) (k_leq_R_bound b)
    simp only [r1, r2, ← smul_sub, ← ad_subtractive_simultaneous_diagonalization_lie, smul_mul_assoc, mul_smul_comm, inv_smul_smul₀ (two_ne_zero' ℝ),
      Finset.smul_sum] at this
    exact this.trans (Finset.sum_congr rfl fun i _ => smul_smul _ _ _)

open rational_cast_linear_maps in
theorem top (field_descent_valuation_3 : F.field_descent_valuation) (hc : Lie.main_structural_properties) (coe : Lie.coefficient_integral_formula) : goal_g := by
  intro D c M a ρ auxiliary_element_data bounded_degree_condition_witness_weighted_valuation h₁ h₂ hg B Γ U 𝔥 E v boolean_component_weight hB hm h1 h2 h3 _
  obtain ⟨one_le_y_x, y2⟩ := c.bij.1 v boolean_component_weight
  obtain ⟨a1, -, -, -, -, -, a2⟩ := hc _ D.L _ D.mem
  obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := a1.surjOn one_le_y_x
  obtain ⟨card_le_two_pow_T, block_matrix_assembly⟩ := (coe D _ (mem_connectedComponentIn D.mem)).2.2 b bound_iterated
  have le_two_pow_T := (c.bij.2 _ one_le_y_x).2.2
  rw [k_leq_R_bound] at card_le_two_pow_T block_matrix_assembly
  rw [y2, card_le_two_pow_T] at le_two_pow_T
  have e1 := (hg.2 v).1
  have e2 : bounded_degree_condition_witness_weighted_valuation.map (MvPolynomial.eval v) * auxiliary_element_data.map (MvPolynomial.eval v) = 1 :=
    Matrix.map_mul.symm.trans (by rw [h₂.1]; exact Matrix.map_one _ (map_zero _) (map_one _))
  rw [le_two_pow_T] at e1
  refine dimension_monotone_in_submodule D U _ ((1 - D.filter_add_step D.y₀) * bounded_degree_condition_witness_weighted_valuation.map (MvPolynomial.eval v)) (auxiliary_element_data.map (MvPolynomial.eval v) * D.filter_add_step D.y₀) E
    (fun z hz => ?_) fun z hz h0 => ?_
  · rw [← mul_assoc]
    refine h3 _ (ad_mem_adjoin_range_ad field_descent_valuation_3 D hm hB h1 ?_ hz)
    rintro _ ⟨γ, hγ, rfl⟩
    have := h2 γ hγ
    have g_inverse_lipschitz : ρ γ = γ.1.1 := (hg.1 γ v).2
    have eventually_property_c_at_top : ρ γ⁻¹ = γ.1⁻¹.1 := (hg.1 γ⁻¹ v).2
    show inner_derivation_mod 𝔥 fun b => γ.1.1.map Int.cast * b * γ.1⁻¹.1.map Int.cast
    rw [← g_inverse_lipschitz, ← eventually_property_c_at_top]
    exact this
  · rw [← mul_assoc, e1] at h0
    exact injective_eventually D (a2 b bound_iterated).1.2 block_matrix_assembly (e1 ▸ e2) hz h0

end almost_complex_lattice_automorphic.group_action_analytic_solution
