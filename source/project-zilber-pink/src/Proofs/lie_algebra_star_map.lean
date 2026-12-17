import Proofs.nullspace_rank_one_update
import Proofs.cartan_classification_killing
import Proofs.lie_algebra_complexification
import Proofs.lie_algebra_intertwining_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.LT.M
open Matrix Complex almost_complex_lattice_automorphic.Lie almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.Top almost_complex_lattice_automorphic.Top.U
open scoped ComplexOrder
variable {n r : ℕ} {L : structure_alt_jac n} {J : vec_2 n ℝ} {E : filtration_structure_filtration_weight_decomposition} {A : Matrix (Fin r) (Fin r) ℤ}

structure structure_lt_m (L : structure_alt_jac n) (J : vec_2 n ℝ) (E : filtration_structure_filtration_weight_decomposition) (ι : Type) [Fintype ι] [DecidableEq ι] where
  ρ : vec_2 n ℂ →ₗ[ℂ] Matrix ι ι ℂ
  h : ι → ℂ
  lie : ∀ x y, ρ (ad L ℂ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x
  tr : ∀ x, (ρ x).trace = 0
  matrix_eq_entrywise : ∀ k p q, ρ (Pi.single k 1) p q ∈ E
  hm : ∀ p, h p ∈ E ∧ star (h p) = h p
  ad_L_anticommutes_with : ∀ x, (ρ x)ᴴ * diagonal h + diagonal h * ρ (star x) = 0
  inj : ∀ x : vec_2 n ℂ, (∀ σ : ℂ ≃+* ℂ, ρ (σ ∘ x) = 0) → x = 0
  eigenvalue_equation_for_P_e : ∀ σ : ℂ ≃+* ℂ, ∃ (a η : ℝ) (ε : ι → ℝ), η ≠ 0 ∧ (∀ p, (ε p = 1 ∨ ε p = -1) ∧ 0 < η * ε p * (σ (h p)).re) ∧
    (2 : ℂ) • (ρ (σ.symm ∘ unit_conjugate J)).map σ = diagonal fun p => I * (a + ε p)

def G (_ : structure_alt_jac n) := vec_2 n ℂ
instance : LieRing (G L) := left_right_mul L ℂ
instance : LieAlgebra ℂ (G L) := la L ℂ
instance : FiniteDimensional ℂ (G L) := inferInstanceAs (FiniteDimensional ℂ (vec_2 n ℂ))
variable (L) in
def star_linear_map : G L →ₛₗ[starRingEnd ℂ] G L := (starLinearEquiv ℂ : vec_2 n ℂ ≃ₗ⋆[ℂ] vec_2 n ℂ).toLinearMap
section
variable (σ : ℂ ≃+* ℂ) (x z : vec_2 n ℂ)
theorem star_commutes_with_ad_mul_vec : σ ∘ (ad L ℂ x *ᵥ z) = ad L ℂ (σ ∘ x) *ᵥ σ ∘ z := funext fun i => by
  simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem star_commutes_with_smul (c : ℂ) : σ ∘ (c • x) = σ c • σ ∘ x := funext fun _ => map_mul σ _ _
theorem star_left_inverse : σ ∘ σ.symm ∘ x = x := funext fun _ => σ.apply_symm_apply _
theorem star_right_inverse : σ.symm ∘ σ ∘ x = x := funext fun _ => σ.symm_apply_apply _
theorem Q_times_opaque_zero_le_J : σ ∘ (0 : vec_2 n ℂ) = 0 := funext fun _ => map_zero σ
theorem star_of_real_is_self (y : vec_2 n ℝ) : star (unit_conjugate y) = unit_conjugate y := funext fun _ => conj_ofReal _
variable {σ x z} in
theorem eigenvector_transfer_under_star {l : ℂ} (h : ad L ℂ x *ᵥ σ ∘ z = l • σ ∘ z) : ad L ℂ (σ.symm ∘ x) *ᵥ z = σ.symm l • z := by
  simpa only [star_commutes_with_ad_mul_vec, star_commutes_with_smul, star_right_inverse] using congrArg (σ.symm ∘ ·) h
end
theorem star_preserves_lie_bracket (x y : G L) : star_linear_map L ⁅x, y⁆ = ⁅star_linear_map L x, star_linear_map L y⁆ := star_commutes_with_ad_mul_vec starRingAut x y
theorem star_involutive_2 (x : G L) : star_linear_map L (star_linear_map L x) = x := star_star (R := vec_2 n ℂ) x
theorem nonsingular_implies_nonzero_det (h : finite_type_cartan_matrix A) : A.det ≠ 0 := fun z => by
  obtain ⟨d, -, p⟩ := h.pos
  obtain ⟨v, a, b⟩ := exists_vecMul_eq_zero_iff.2 z
  have := p.dotProduct_mulVec_pos a
  rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, b, zero_dotProduct] at this
  exact this.false
theorem integer_valued_function_range_two {ι : Type} [Finite ι] {ν : ι → ℤ} (h : ∀ p q, ν p - ν q ≤ 1) : ∃ k, ∀ p, ν p = k ∨ ν p = k + 1 := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0, isEmptyElim⟩
  · obtain ⟨q, a⟩ := Finite.exists_min ν
    exact ⟨ν q, fun p => by have := a p; have := h p q; omega⟩
theorem map_mulVec_rational_matrix (φ : ℂ →ₗ[E] ℂ) {κ : Type} [Fintype κ] {a : κ → ℂ} (h : ∀ k, a k ∈ E) (x : κ → ℂ) :
    φ (∑ k, a k * x k) = ∑ k, a k * φ (x k) :=
  (map_sum φ _ _).trans (Finset.sum_congr rfl fun k _ => φ.map_smul ⟨_, h k⟩ _)
theorem ad_map_linear_eq (φ : ℂ →ₗ[E] ℂ) {y : vec_2 n ℂ} (h : ∀ k, y k ∈ E) (x : vec_2 n ℂ) : φ ∘ (ad L ℂ y *ᵥ x) = ad L ℂ y *ᵥ φ ∘ x :=
  funext fun i => map_mulVec_rational_matrix φ (fun j => by
    rw [ad, Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (h k) (intCast_mem E _)) x
theorem prod_neg_one_pow {ι : Type} [DecidableEq ι] (s : Finset ι) (a : ι → ℤ) : ∏ i ∈ s, (-1 : ℝ) ^ a i = (-1) ^ ∑ i ∈ s, a i := by
  induction s using Finset.induction with
  | empty => simp
  | insert i s m ih => rw [Finset.prod_insert m, Finset.sum_insert m, ih, zpow_add₀ (by norm_num)]

namespace bounded_commuting_family
variable (P : root_data_structure L J E A ⊤)
include P
theorem gen (W : Submodule ℂ (vec_2 n ℂ)) (a : Lie.Sub L W) (b : ∀ (σ : ℂ ≃+* ℂ) i, σ ∘ P.e i ∈ W) (x) : x ∈ W :=
  P.gen.2 ⟨a, b⟩ (span_rational_characterization.2 fun _ => trivial)
theorem c_i_in_E (cm : matrix_entrywise_bounded_analytic E) (i) : P.c i ∈ E := by
  obtain ⟨k, a⟩ := Function.ne_iff.1 (P.mem i).1
  have b : star (P.e i k) = P.c i * P.f i k := congrFun (P.mem i).2.2 k
  rw [eq_div_of_mul_eq (right_ne_zero_of_mul (b ▸ star_ne_zero.2 a)) b.symm]
  exact div_mem (cm.2.2 starRingAut _ ((P.mem i).2.1 k).1).1 ((P.mem i).2.1 k).2
theorem property_embedding_monotone_in_R (cm : matrix_entrywise_bounded_analytic E) (σ : ℂ ≃+* ℂ) (i) : star (σ ∘ P.e i) = σ (P.c i) • σ ∘ P.f i := by
  rw [← star_commutes_with_smul, ← (P.mem i).2.2]
  exact funext fun k => (cm.2.2 σ _ ((P.mem i).2.1 k).1).2.symm
theorem nat_literal_bound (cm : matrix_entrywise_bounded_analytic E) (σ : ℂ ≃+* ℂ) : (∀ i, σ (P.c i) ≠ 0 ∧ star (σ (P.c i)) = σ (P.c i) ∧
    star_linear_map L (σ ∘ P.f i) = (σ (P.c i))⁻¹ • σ ∘ P.e i) ∧ projection_pair_data (L := G L) A (fun i => σ ∘ P.e i) fun i => σ ∘ P.f i :=
  exp_action_on_X (star_linear_map L) star_preserves_lie_bracket star_involutive_2 (property_embedding_monotone_in_R P cm σ) P.eval_shift_hom.1.two (U.bounded_commuting_family.spectrum_ncard P σ) (fun i j => by
    have := congrArg (σ ∘ ·) (P.rel i j).1
    simp only [commutator_x, star_commutes_with_ad_mul_vec] at this
    exact this.trans (funext fun k => map_zsmul σ _ _)) fun i j d =>
    (star_commutes_with_ad_mul_vec σ _ _).symm.trans ((congrArg (σ ∘ ·) ((P.rel i j).2 d)).trans (Q_times_opaque_zero_le_J σ))
theorem unit_factor_of_two (cm : matrix_entrywise_bounded_analytic E) (σ : ℂ ≃+* ℂ) (i) : ad L ℂ (unit_conjugate J) *ᵥ σ ∘ P.f i = -(I * P.μ σ i) • σ ∘ P.f i :=
  bracket_star_conjugation (star_linear_map L) star_preserves_lie_bracket (property_embedding_monotone_in_R P cm σ) (nat_literal_bound P cm σ).1 (star_of_real_is_self J) (by simp) (P.eigenvalue_equation_for_P_e σ i)
variable (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) (cm : matrix_entrywise_bounded_analytic E)
include left_kernel_of_one_minus_eps cm
theorem top (x : G L) : ∃ y ∈ closure_transfer_across_spans (L := G L) P.e P.f, x - y ∈ cast_vec_int_to_rat (L := G L) P.e P.f := by
  have : LieAlgebra.IsKilling ℂ (G L) := membership_implies_lie_property L ℂ left_kernel_of_one_minus_eps
  have k := P.witt_ideal (closure_transfer_across_spans (L := G L) P.e P.f).toSubmodule (fun x a y b => LieSubalgebra.lie_mem (L := G L) _ a b) (embed_single_slice (L := G L))
  refine main_theorem_27 (L := G L) (gen P (closure_transfer_across_spans (L := G L) P.e P.f).normalizer.toSubmodule (fun x a y b => LieSubalgebra.lie_mem (L := G L) _ a b) fun σ i =>
    p_adic_norm_formula (L := G L) fun j => ⟨k σ i j, ?_⟩) x
  have s := (nat_literal_bound P cm (RingEquiv.refl ℂ)).1
  have := star_preserves_span (star_linear_map L) star_preserves_lie_bracket (fun i => (P.mem i).2.2) s (k (σ.trans starRingAut) i j)
  replace this : ad L ℂ (star (star (σ ∘ P.e i))) *ᵥ star (P.e j) ∈ (closure_transfer_across_spans (L := G L) P.e P.f).toSubmodule := (star_preserves_lie_bracket _ _ ▸ this :)
  rw [star_star, (P.mem j).2.2, mulVec_smul] at this
  exact (Submodule.smul_mem_iff _ (s j).1).1 this
theorem reindexed_product_function (σ : ℂ ≃+* ℂ) (i) : 0 < (-(σ (P.c i)).re)⁻¹ * (-1) ^ P.μ σ i := by
  have q : (-(transpose_relation L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))).map ofReal = -(transpose_relation L ℂ * (1 + (2 : ℂ) • ad L ℂ (unit_conjugate J) ^ 2)) := by
    rw [complex_set_is_real_embedding, ad_complex_lifts_real, two_smul, two_smul]
    change ofRealHom.mapMatrix _ = -(ofRealHom.mapMatrix _ * (1 + (ofRealHom.mapMatrix _ ^ 2 + ofRealHom.mapMatrix _ ^ 2)))
    simp only [map_neg, map_mul, map_add, map_one, map_pow]
  have a := prop_to_sign (star_linear_map L) star_preserves_lie_bracket (property_embedding_monotone_in_R P cm σ) (nat_literal_bound P cm σ).1 (nat_literal_bound P cm σ).2 P.eval_shift_hom.1.two (U.bounded_commuting_family.spectrum_ncard P σ) (star_of_real_is_self J) (killingForm ℂ (G L))
    (LieModule.traceForm_apply_lie_apply ℂ _ _) (fun (y : vec_2 n ℂ) d => by
      have := (q ▸ one_over_E_positive left_kernel_of_one_minus_eps.2).dotProduct_mulVec_pos d
      rw [neg_mulVec, dotProduct_neg, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec] at this
      exact this.trans_eq (congrArg _ (bracket_of_function_space_elements L ℂ _ _).symm)) (P.eigenvalue_equation_for_P_e σ i)
  have b := congrArg (· *ᵥ σ ∘ P.e i) (ad_left_cubed_is_neg_self left_kernel_of_one_minus_eps)
  simp only [pow_three, ← mulVec_mulVec, show ad L ℂ (unit_conjugate J) *ᵥ _ = _ from P.eigenvalue_equation_for_P_e σ i, mulVec_smul, neg_mulVec, smul_smul,
    ← neg_smul] at b
  have d : ((P.μ σ i * ((P.μ σ i - 1) * (P.μ σ i + 1)) : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination I * smul_left_injective ℂ (U.bounded_commuting_family.spectrum_ncard P σ i) b - ((P.μ σ i : ℂ) ^ 3 * (I * I - 1) + P.μ σ i) * I_mul_I
  have := (pos_iff.1 a).1
  simp only [Int.cast_eq_zero, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at d
  rcases d with d | d | d <;> rw [d] at this ⊢ <;> norm_num at this ⊢ <;> simpa using this
end bounded_commuting_family

theorem matrix_entry_in_integral_closure {κ : Type} [Fintype κ] {e f : Fin r → vec_2 n ℂ} (ρ : vec_2 n ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (lie : ∀ x y, ρ (ad L ℂ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x)
    (m : ∀ i, (∀ k, e i k ∈ E ∧ f i k ∈ E) ∧ (∀ p q, ρ (e i) p q ∈ E) ∧ ∀ p q, ρ (f i) p q ∈ E)
    (z : ∀ x, (∀ i, ad L ℂ x *ᵥ e i = 0 ∧ ad L ℂ x *ᵥ f i = 0) → ρ x = 0)
    (top : ∀ x : G L, ∃ y ∈ closure_transfer_across_spans (L := G L) e f, x - y ∈ cast_vec_int_to_rat (L := G L) e f) (l p q) : ρ (Pi.single l 1) p q ∈ E := by
  let W : Submodule ℂ (vec_2 n ℂ) := ⟨⟨⟨{x | ∀ φ : ℂ →ₗ[E] ℂ, ρ (φ ∘ x) = (ρ x).map φ}, fun {x y} u v φ => by
    rw [map_add, Matrix.map_add _ φ.map_add, ← u, ← v, ← map_add]; exact congrArg ρ (funext fun k => φ.map_add _ _)⟩, fun φ => by
    rw [map_zero, Matrix.map_zero _ φ.map_zero, ← ρ.map_zero]; exact congrArg ρ (funext fun k => φ.map_zero)⟩, fun c x u φ => by
    rw [map_smul]; exact u (φ ∘ₗ LinearMap.mul E ℂ c)⟩
  have k : ∀ y : vec_2 n ℂ, (∀ k, y k ∈ E) → (∀ p q, ρ y p q ∈ E) → y ∈ W ∧ ∀ x ∈ W, ad L ℂ y *ᵥ x ∈ W := fun y b c => by
    have u : ∀ φ : ℂ →ₗ[E] ℂ, ∀ v ∈ E, φ v = φ 1 * v := fun φ v m => by
      simpa [mul_comm] using map_mulVec_rational_matrix φ (κ := Unit) (fun _ => m) 1
    refine ⟨fun φ => ((congrArg ρ (funext fun k => u φ _ (b k))).trans (ρ.map_smul (φ 1) y)).trans
      (Matrix.ext fun p q => (u φ _ (c p q)).symm), fun x m φ => ?_⟩
    rw [ad_map_linear_eq φ b, lie, m, lie]
    ext p q
    simp only [Matrix.sub_apply, map_apply, map_sub, mul_apply, mul_comm (ρ x _ _), mul_comm (φ _), map_mulVec_rational_matrix φ (c p),
      map_mulVec_rational_matrix φ fun k => c k q]
  have matrix_right_inverse := fun i => k _ (fun l => ((m i).1 l).1) (m i).2.1
  have matrix_left_inverse := fun i => k _ (fun l => ((m i).1 l).2) (m i).2.2
  obtain ⟨φ, hφ⟩ := (Algebra.linearMap E ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have := all (L := G L) top W (fun (x : vec_2 n ℂ) a φ => by
    have u : ∀ y : vec_2 n ℂ, (∀ k, y k ∈ E) → ad L ℂ x *ᵥ y = 0 → ad L ℂ (φ ∘ x) *ᵥ y = 0 := fun y b c => by
      rw [ad_antisymmetric_simultaneous_diagonalization_lie, neg_eq_zero] at c ⊢
      rw [← ad_map_linear_eq φ b, c]; exact funext fun _ => φ.map_zero
    rw [z x a, Matrix.map_zero _ φ.map_zero]
    exact z _ fun i => ⟨u _ (fun l => ((m i).1 l).1) (a i).1, u _ (fun l => ((m i).1 l).2) (a i).2⟩)
    (fun i => ⟨(matrix_right_inverse i).1, (matrix_left_inverse i).1⟩) (fun i x a => ⟨(matrix_right_inverse i).2 x a, (matrix_left_inverse i).2 x a⟩) (Pi.single l 1 : vec_2 n ℂ) (Algebra.linearMap E ℂ ∘ₗ φ)
  have q_bracket_bound : (Algebra.linearMap E ℂ ∘ₗ φ) ∘ (Pi.single l 1 : vec_2 n ℂ) = (Pi.single l 1 : vec_2 n ℂ) := funext fun j => by
    rw [Function.comp, Pi.single_apply]; split_ifs
    exacts [congrArg Subtype.val (LinearMap.congr_fun hφ 1), map_zero _]
  exact Set.mem_of_eq_of_mem (congrFun₂ ((congrArg ρ q_bracket_bound).symm.trans this) p q) (φ _).2

attribute [local instance 100] LieRing.ofAssociativeRing in
theorem rep (P : root_data_structure L J E A ⊤) (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) (cm : matrix_entrywise_bounded_analytic E) (ad_orthogonality : Ab A (Set.range P.μ)) :
    ∃ s : Finset (Fin r → ℤ), s.Nonempty ∧ Nonempty (structure_lt_m L J E s) := by
  have : LieAlgebra.IsKilling ℂ (G L) := membership_implies_lie_property L ℂ left_kernel_of_one_minus_eps
  obtain ⟨ϖ, ⟨w_is_grade_zero, w⟩, iterated_power_tower_bounded_height_finiteness⟩ := ad_orthogonality
  have d := nonsingular_implies_nonzero_det P.eval_shift_hom.1
  have t := P.eval_shift_hom.1.two
  obtain ⟨s, a, zeta_norm_bounds, extract_witness_from_existential_bounded_field_degree_framework⟩ := orbit_pair_finite d w
  have r' := shift_matrices_form_representation t P.eval_shift_hom.1.neg zeta_norm_bounds extract_witness_from_existential_bounded_field_degree_framework
  have top := bounded_commuting_family.top P left_kernel_of_one_minus_eps cm
  obtain ⟨sf, nat_literal_bound⟩ : _ ∧ projection_pair_data (L := G L) A P.e P.f := bounded_commuting_family.nat_literal_bound P cm (RingEquiv.refl ℂ)
  have ne := fun i => (P.mem i).1
  obtain ⟨ρ, lie, val, z⟩ := nat_literal_bound.lie_rep_extension_with_vanishing d t ne r' shift_matrix_hermitian_eq_transpose top
  have o := (a 0).2 .z
  have ne' : ∀ i, intertwining_data_cone_pullback_descent s i ≠ 0 := fun i => (P.eval_shift_hom.1.con {i | intertwining_data_cone_pullback_descent s i ≠ 0} ((Function.ne_iff.1 w_is_grade_zero).imp fun i b q => b (by
      simpa [q] using (congrFun₂ (shift_matrix_commutator_diagonal t zeta_norm_bounds extract_witness_from_existential_bounded_field_degree_framework i) ⟨0, o⟩ ⟨0, o⟩).symm)) fun i b j c q => b (by
      have := r'.he i j
      rw [q, zero_lie, zero_lie, ← Int.cast_smul_eq_zsmul ℂ] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (Int.cast_ne_zero.2 c))).ge trivial
  have E_in_algebra : ∀ i p q, intertwining_data_cone_pullback_descent s i p q ∈ E := fun i p q => by rw [intertwining_data_cone_pullback_descent, of_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  refine ⟨s, ⟨0, o⟩, ⟨⟨ρ, _, lie, ad_trace_zero (L := G L) top lie val z, matrix_entry_in_integral_closure ρ lie (fun i => ⟨(P.mem i).2.1, fun p q =>
    Set.mem_of_eq_of_mem (congrFun₂ (val i).1 p q) (E_in_algebra i p q), fun p q => 
    Set.mem_of_eq_of_mem (congrFun₂ (val i).2 p q) (E_in_algebra i q p)⟩) z top, fun p => ⟨prod_mem fun i _ => zpow_mem
    (inv_mem (neg_mem (bounded_commuting_family.c_i_in_E P cm i))) _, ?_⟩, ad_L_anticommutes_with (star_linear_map L) star_preserves_lie_bracket star_involutive_2 (fun i => (P.mem i).2.2) top lie val z sf,
    fun x b => ad_trivial_kernel left_kernel_of_one_minus_eps (ext_of_mulVec_single fun l => (bounded_commuting_family.gen P (LinearMap.ker (ad L ℂ x).mulVecLin) (fun x u y v => ?_)
      (fun σ i => ?_) _).trans (zero_mulVec _).symm), fun σ => ?_⟩⟩⟩
  · simp only [star_prod, star_zpow₀, star_inv₀, star_neg, show ∀ i, star (P.c i) = P.c i from fun i => (sf i).2.1]
  · rw [LinearMap.mem_ker, mulVecLin_apply] at u v ⊢
    rw [commutator_x, twisted_discriminant, u, v, ad_zero_simultaneous_diagonalization_lie, zero_mulVec, mulVec_zero, add_zero]
  · have : σ ∘ (ad L ℂ (σ.symm ∘ x) *ᵥ P.e i) = σ ∘ (0 : vec_2 n ℂ) := congrArg (fun w : vec_2 n ℂ => σ ∘ w)
      (equiv_extension_pointwise_iff (L := G L) top lie val nat_literal_bound r' d t ne ne' (b σ.symm) i).1
    rwa [star_commutes_with_ad_mul_vec, star_left_inverse, Q_times_opaque_zero_le_J] at this
  obtain ⟨q, hq⟩ := sup_of_scaled_elements (L := G L) (x := σ.symm ∘ unit_conjugate J) lie val z nat_literal_bound d (shift_matrix_commutator_diagonal t zeta_norm_bounds extract_witness_from_existential_bounded_field_degree_framework) (γ := σ.symm I) (μ := P.μ σ) fun i =>
    ⟨(eigenvector_transfer_under_star (P.eigenvalue_equation_for_P_e σ i)).trans (congrArg (· • P.e i) (by rw [map_mul, map_intCast])),
      (eigenvector_transfer_under_star (bounded_commuting_family.unit_factor_of_two P cm σ i)).trans (congrArg (· • P.f i) (by rw [map_neg, map_mul, map_intCast]))⟩
  obtain ⟨j, hj⟩ := integer_valued_function_range_two (ν := fun m : s => m.1 ⬝ᵥ P.μ σ) fun m m' =>
    (sub_dotProduct _ _ _).symm.trans_le (iterated_power_tower_bounded_height_finiteness _ ⟨σ, rfl⟩ _ _ ((a _).1 m.2) ((a _).1 m'.2))
  refine ⟨2 * q - 2 * j - 1, (-1) ^ j, fun m => 2 * j + 1 - 2 * (m.1 ⬝ᵥ P.μ σ : ℤ), zpow_ne_zero _ (by norm_num), fun m => ?_, ?_⟩
  · have u : 0 < ∏ i, ((-(σ (P.c i)).re)⁻¹ * (-1) ^ P.μ σ i) ^ m.1 i := Finset.prod_pos fun i _ => zpow_pos (bounded_commuting_family.reindexed_product_function P left_kernel_of_one_minus_eps cm σ i) _
    have v : σ (∏ i, (-P.c i)⁻¹ ^ m.1 i) = (∏ i, (-(σ (P.c i)).re)⁻¹ ^ m.1 i : ℝ) := by
      push_cast
      simp only [map_prod, map_zpow₀, map_inv₀, map_neg, conj_eq_iff_re.1 ((bounded_commuting_family.nat_literal_bound P cm σ).1 _).2.1]
    simp only [mul_zpow, Finset.prod_mul_distrib, ← _root_.zpow_mul, prod_neg_one_pow, mul_comm (P.μ σ _)] at u
    rw [v, ofReal_re]
    rcases hj m with g | g <;> rw [show ∑ i, _ = _ from g] at u <;> simp only [g]
    · exact ⟨.inl (by ring), u.trans_eq (by ring)⟩
    · exact ⟨.inr (by push_cast; ring), u.trans_eq (by rw [zpow_add_one₀ (by norm_num)]; push_cast; ring)⟩
  · refine (congrArg (fun M : Matrix s s ℂ => (2 : ℂ) • M.map σ) hq).trans ?_
    refine (congrArg _ (diagonal_map (map_zero σ))).trans ((diagonal_smul _ _).symm.trans (congrArg diagonal (funext fun m => ?_)))
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_sub, map_ratCast, map_intCast, RingEquiv.apply_symm_apply]
    push_cast; ring
end almost_complex_lattice_automorphic.LT.M
