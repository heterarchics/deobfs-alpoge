import Proofs.block_triangular_units
import Proofs.sl2_nilpotent_eigenvalue
import Proofs.nilpotent_exp_unipotent
import Proofs.centralizer_algebraic_group
import Proofs.weight_submodule_props
import Proofs.iwasawa_decomposition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open Matrix Polynomial algebraic_group_decomposition
open diophantine_valuation_approximation (parameter_conditions)
section
variable {n : ℕ} {Lt : structure_alt_jac n} {F : Type} [Field F] [CharZero F]
theorem eigenvalue_span_submodule {h : vec_2 n F} (z : ∃ t : Finset ℤ, aeval (ad Lt F h) (∏ i ∈ t, (X - C i : ℤ[X])) = 0) (N : Submodule F (vec_2 n F))
    (k : ∀ (i : ℤ) x, ad Lt F h *ᵥ x = (i : F) • x → x ∈ N) (x : vec_2 n F) : x ∈ N := by
  obtain ⟨t, z⟩ := z
  refine unipotent_submonoid_and_eigenvector_separation.matrix_image (L := Lt) (s := t) (O := {h}) (fun a m => ?_) (fun a m b m' => ?_) N
    (fun χ x w => k _ x (w h (Finset.mem_singleton_self h))) x
  · rw [Finset.mem_singleton.1 m, unipotent_submonoid_and_eigenvector_separation.integral_matrix, ← z, ← aeval_map_algebraMap F _ (∏ i ∈ t, (X - C i : ℤ[X])), Lagrange.nodal_eq,
      Polynomial.map_prod]
    simp
  · rw [Finset.mem_singleton.1 m, Finset.mem_singleton.1 m', L.ad_self_zero]
    simp
theorem ad_eigenvalue_determines_matrix {h : vec_2 n F} (z : ∃ t : Finset ℤ, aeval (ad Lt F h) (∏ i ∈ t, (X - C i : ℤ[X])) = 0) {A B : sq_matrix n F}
    (k : ∀ (i : ℤ) x, ad Lt F h *ᵥ x = (i : F) • x → A *ᵥ x = B *ᵥ x) : A = B :=
  mulVec_injective (funext (eigenvalue_span_submodule z (LinearMap.eqLocus A.mulVecLin B.mulVecLin) k))
theorem commuting_ad_eigenvalue_action (u : (transpose_relation Lt ℚ).det ≠ 0) {y : sq_matrix n F} (a : Lie.is_good_transform Lt y) {z : vec_2 n F} (c : Commute y (ad Lt F z)) : y *ᵥ z = z :=
  sub_eq_zero.1 (to_real_block_matrix.ad_compat_cast (det_nonzero_over_Q_implies_K u) (by rw [L.ad_subtractive_simultaneous_diagonalization_lie, a.1.mul_right_cancel ((a.2 z).symm.trans c.eq), sub_self]))
theorem graded_component_vanishing_p_adic_valuation_galois_2 {E y : sq_matrix n F} (d : Fin n → ℤ) (h : (diagonal fun a => (d a : F)) * E - E * (diagonal fun a => (d a : F)) = (2 : F) • E)
    (A : ∀ x (k : ℤ), k < 0 → Commute x E → (diagonal fun a => (d a : F)) * x - x * (diagonal fun a => (d a : F)) = (k : F) • x → x = 0)
    (c : Commute y E) (a b) (lt : d a < d b) : y a b = 0 := by
  have h1 : ∀ a b, E a b = 0 ∨ d a = d b + 2 := fun a b => or_iff_not_imp_left.2 fun z => by
    have := congrFun (congrFun h a) b
    rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, mul_comm (E a b), ← sub_mul] at this
    exact_mod_cast eq_add_of_sub_eq' (mul_right_cancel₀ z this)
  have := A (.of fun i j => if d i - d j = d a - d b then y i j else 0) _ (sub_neg.2 lt) (Matrix.ext fun i j => by
    have e := congrFun (congrFun c.eq i) j
    simp only [Matrix.mul_apply, of_apply] at e ⊢
    by_cases f : d i - d j = d a - d b + 2
    · refine (Finset.sum_congr rfl fun l _ => ?_).trans (e.trans (Finset.sum_congr rfl fun l _ => ?_))
      · exact (h1 l j).elim (fun z => by simp [z]) fun z => by rw [if_pos (by omega)]
      · exact (h1 i l).elim (fun z => by simp [z]) fun z => by rw [if_pos (by omega)]
    · refine (Finset.sum_eq_zero fun l _ => ?_).trans (Finset.sum_eq_zero fun l _ => ?_).symm
      · exact (h1 l j).elim (fun z => by simp [z]) fun z => by rw [if_neg (by omega), zero_mul]
      · exact (h1 i l).elim (fun z => by simp [z]) fun z => by rw [if_neg (by omega), mul_zero]) (Matrix.ext fun i j => by
    rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, of_apply]
    split_ifs with f
    · rw [← f, Int.cast_sub, smul_eq_mul]
      ring
    · simp)
  simpa using congrFun (congrFun this a) b
theorem isUnit_of_coprime_p (A : Subring F) {m : ℕ} (h0 : m ≠ 0) (h : (m : F)⁻¹ ∈ A) : IsUnit (m : A) :=
  IsUnit.of_mul_eq_one ⟨_, h⟩ (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 h0)))
omit [CharZero F] in
theorem lie_condition_preserved_under_map {F' : Type} [Field F'] (f : F →+* F') {g : sq_matrix n F} (h : Lie.is_good_transform Lt (g.map f)) : Lie.is_good_transform Lt g := by
  have e : ∀ x, (ad Lt F x).map f = ad Lt F' (f ∘ x) := fun x => Matrix.ext fun i j => by simp [ad, Matrix.sum_apply]
  refine ⟨(isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => ((isUnit_iff_isUnit_det _).1 h.1).ne_zero ?_),
    fun x => Matrix.map_injective f.injective ?_⟩
  · exact (f.map_det g).symm.trans (by rw [z, map_zero])
  · simp only [Matrix.map_mul, e, show f ∘ (g *ᵥ x) = g.map f *ᵥ f ∘ x from funext (RingHom.map_mulVec f g _)]
    exact h.2 _
omit [CharZero F] in
theorem separable_element.map {F' : Type} [Field F'] (f : F →+* F') {g : sq_matrix n F} (h : separable_element g) : separable_element (g.map f) := by
  refine (Separable.map (f := f) h).of_dvd (minpoly.dvd _ _ ?_)
  rw [show g.map f = f.mapMatrix g from rfl, ← map_aeval_eq_aeval_map (RingHom.ext fun a => (diagonal_map (map_zero f)).symm),
    minpoly.aeval, map_zero]
variable {l : ℕ} {H : frobenius_lift_framework.graded_structure n l} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} {μ ν ρ : Fin l → ℤ} {O : ValuationSubring F} {ϖ : Fˣ} {g : sq_matrix n F}
omit [CharZero F] in
theorem diagonal_satisfies_weight_condition_p_adic_valuation_galois_2 (d : Fin n → F) : strict_weight_vanishing H ν (diagonal d) := iff_nonneg.2 (blockTriangular_diagonal d)
theorem unit_equiv_eigenvalue_shift (σ : Std H) {A : Subring F} (r : ∀ a, 0 < H.wt a ⬝ᵥ ρ → 0 ≤ H.wt a ⬝ᵥ ν) (h : g ∈ p_adic_field_data H Λ A ρ) : strict_weight_vanishing H ν g :=
  fun i j a => ((existence_bound_constant σ F).unipotent_le_weight_submonoid (C := ⟨⟨{v | 0 ≤ v ⬝ᵥ ν}, fun {x y} (a : 0 ≤ x ⬝ᵥ ν) (b : 0 ≤ y ⬝ᵥ ν) =>
    show 0 ≤ (x + y) ⬝ᵥ ν by rw [add_dotProduct]; exact add_nonneg a b⟩,
    (zero_dotProduct ν).ge⟩) (fun i _ b => r i b.2) h).2 i j fun b => a.not_ge (sub_nonneg.1 (LE.le.trans_eq b (sub_dotProduct _ _ ν)))
theorem existence_of_conjugating_element_and_fixed_vector (δ : differential_order.graded_hopf_algebra_structure H O.toSubring) (a : Lie.is_good_transform H.L g) (subgroup_finiteness_property_base : ¬ separable_element g) : ∃ k ∈ G H ⊤ O.toSubring, ∃ ν, ∃ z ≠ 0,
    (∀ y, Commute y g → strict_weight_vanishing H ν (k * y * k⁻¹)) ∧ (∀ i, (k *ᵥ z) i ≠ 0 → 0 < H.wt i ⬝ᵥ ν) ∧
    ∀ y, Lie.is_good_transform H.L y → Commute y g → y *ᵥ z = z := by
  have σ := δ.constant_direction_field
  have u := (existence_bound_constant σ ℚ).transpose_relation.ne_zero
  obtain ⟨s, z, h, delta_x_expansion_sum, delta_eq_difference, -, -, -, -, h_main_implication, commutator_prop_imp, h_exponential_bound⟩ := lie_element_decomposition u a
  obtain ⟨_, -, nil⟩ := diagonalization_by_weight_action_algebraic_group_decomposition_2 _ _ H σ
  obtain ⟨k, matrix_right_inverse, ν, matrix_left_inverse⟩ := nil ⊤ F h (eq_top_iff.2 fun x _ => eigenvalue_span_submodule delta_x_expansion_sum _ (fun i x b =>
    Submodule.mem_iSup_of_mem i (Module.End.mem_eigenspace_iff.2 b)) x)
  rw [K_equals_G_when_two_is_unit two_ne_zero.isUnit] at matrix_right_inverse
  obtain ⟨ρ, r1, r2, -⟩ := σ.refine ν
  obtain ⟨v, v1, t, t1, k₀, unit_shift_lemma, e⟩ := δ.Iwasawa_decomposition (fun a b _ => r1 a b) matrix_right_inverse
  obtain ⟨-, i_two_ge_one, inv_gamma_mul_eq_one⟩ := inverse_in_group σ matrix_right_inverse
  have hm := ((existence_bound_constant σ F).G_is_in_domain matrix_right_inverse).2
  have f : strict_weight_vanishing H ν (v * t) := (unit_equiv_eigenvalue_shift σ r2 v1).mul (let ⟨d, b⟩ := torus_element_is_diagonal t1; b ▸ diagonal_satisfies_weight_condition_p_adic_valuation_galois_2 d)
  have relation_B_unique : IsUnit (v * t) := isUnit_of_mul_isUnit_left (e ▸ g_set_elements_are_units σ matrix_right_inverse)
  have e0 : k₀ = (v * t)⁻¹ * k := by rw [e, ← Matrix.mul_assoc, (unit_mul_inv_eq_one_p_adic_valuation_galois_2 relation_B_unique).2, Matrix.one_mul]
  have e1 : ad H.L F (k *ᵥ h) *ᵥ k *ᵥ z = (2 : F) • k *ᵥ z := by rw [← L.parabolic_automorphism_structure.commutator_x hm, delta_eq_difference, mulVec_smul]
  have e2 : ∀ x, matrix_conjugate inv_gamma_mul_eq_one i_two_ge_one (ad H.L F (k *ᵥ x)) = ad H.L F x := fun x => by
    rw [show matrix_conjugate inv_gamma_mul_eq_one i_two_ge_one _ = k⁻¹ * _ * k from rfl, Matrix.mul_assoc, ← hm, ← Matrix.mul_assoc, inv_gamma_mul_eq_one, Matrix.one_mul]
  refine ⟨k₀, unit_shift_lemma, ν, z, mt h_main_implication subgroup_finiteness_property_base, fun y c => ?_, fun i b => ?_, fun y b c => commuting_ad_eigenvalue_action u b (commutator_prop_imp y c)⟩
  · rw [show k₀⁻¹ = k⁻¹ * (v * t) from inv_eq_left_inv (by rw [Matrix.mul_assoc, ← e, inv_gamma_mul_eq_one]), e0, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ k, Matrix.mul_assoc _ _ k⁻¹]
    refine ((f.action_preserves_membership relation_B_unique).mul (graded_component_vanishing_p_adic_valuation_galois_2 (E := ad H.L F (k *ᵥ z)) _ (by rw [← matrix_left_inverse, ← L.ad_antisymmetry_lie_algebra_adjoint_properties, e1, L.ad_smul_linear_bilinear_symplectic_bounds]) (fun x c c0 b d => ?_)
      (L.parabolic_automorphism_structure.ad_linear_expansion hm i_two_ge_one z ▸ (commutator_prop_imp y c).map (matrix_conjugate i_two_ge_one inv_gamma_mul_eq_one)))).mul f
    have := h_exponential_bound (matrix_conjugate inv_gamma_mul_eq_one i_two_ge_one x) c c0 (e2 z ▸ b.map _) (by
      rw [← e2 h, ← map_mul, ← map_mul, ← map_sub, matrix_left_inverse, d, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul])
    rw [← Matrix.one_mul x, ← Matrix.mul_one (1 * x), ← i_two_ge_one, Matrix.mul_assoc k, ← Matrix.mul_assoc _ k, Matrix.mul_assoc k,
      show k⁻¹ * x * k = 0 from this, Matrix.mul_zero, Matrix.zero_mul]
  · rw [e0, ← mulVec_mulVec, mulVec, dotProduct] at b
    obtain ⟨j, -, b⟩ := Finset.exists_ne_zero_of_sum_ne_zero b
    have := congrFun e1 j
    rw [matrix_left_inverse, mulVec_diagonal] at this
    have h2 : H.wt j ⬝ᵥ ν = 2 := by exact_mod_cast mul_right_cancel₀ (right_ne_zero_of_mul b) this
    have := mt (f.action_preserves_membership relation_B_unique i j) (left_ne_zero_of_mul b)
    omega
theorem root_string_ratio_bound (δ : differential_order.graded_hopf_algebra_structure H O.toSubring) (h : ϖ.1 ∈ O.toSubring) (a : g ∈ G H Λ O.toSubring) (f : strict_weight_vanishing H ν g) :
    H.nat_poly_bound_growth_bound_predicates ν ϖ * g * H.nat_poly_bound_growth_bound_predicates (-ν) ϖ ∈ G H Λ O.toSubring := δ.int
  (mul_mem (mul_mem (torus_in_group_G (differential_order.mem_T _ _)) (monotone_of_G le_rfl le_top a)) (torus_in_group_G (differential_order.mem_T _ _))) fun i j => by
    rw [frobenius_lift_framework.graded_structure.nat_poly_bound_growth_bound_predicates, frobenius_lift_framework.graded_structure.nat_poly_bound_growth_bound_predicates, mul_diagonal, diagonal_mul]
    by_cases b : H.wt i ⬝ᵥ ν < H.wt j ⬝ᵥ ν
    · rw [f i j b, mul_zero, zero_mul]
      exact zero_mem _
    · rw [mul_right_comm, ← Units.val_mul, ← _root_.zpow_add]
      exact mul_mem (differential_order.uniformizer_power_in_A h (by rw [dotProduct_neg]; omega)) (G_entries_in_A δ.two a i j)
theorem mul_comm_le_mul_pow_add {A : Subring F} [IsLocalRing A] (γ : unit_separated_ring H A) (δ : differential_order.graded_hopf_algebra_structure H A) (h : ϖ.1 ∈ A)
    (hm : ∀ a ∈ IsLocalRing.maximalIdeal A, ϖ⁻¹.1 * a.1 ∈ A) (m : ∀ i, H.wt i ⬝ᵥ μ ≤ 1) (ν) (hg : parameter_conditions H Λ A ϖ μ g) :
    ∃ μ', algebraic_group_decomposition.compatible_data H Λ μ μ' ∧ ∃ k ∈ G H Λ A, strict_weight_vanishing H ν k ∧ ∃ k' ∈ G H Λ A, g = k * H.nat_poly_bound_growth_bound_predicates μ' ϖ * k' := by
  obtain ⟨_, kappa_injective, k', matrix_left_inverse, rfl⟩ := hg
  obtain ⟨k, matrix_right_inverse, rfl⟩ := differential_order.G_over_A_lifts_to_top γ.two kappa_injective
  obtain ⟨ρ, r1, r2, -⟩ := γ.constant_direction_field.refine ν
  obtain ⟨η, e1, e2, -⟩ := γ.constant_direction_field.refine (-μ)
  obtain ⟨u, u1, s, ⟨s1, w, s2, cancellation_mod_three⟩, y, one_le_y_x, v, v1, y2, rfl⟩ := γ.local_ring_group_factorization δ (fun a b _ => r1 a b) (fun a b _ => e1 a b) matrix_right_inverse
  obtain ⟨μ', hμ⟩ := differential_order.dual_rep w μ
  obtain ⟨-, z, integer_matrix_one, total_scale⟩ := centralizer_char_algebraic_group_decomposition.1 (mul_mem (Submonoid.mem_comap.1 (γ.equiv_extension_pointwise_iff δ (IsLocalRing.residue A) (M := (centralizer_submonoid H μ Λ A ϖ).comap A.subtype.mapMatrix)
    (fun i a b c d => Submonoid.mem_comap.2 (map_x_component A.subtype γ.two i c ▸ root_vector_in_submonoid a b c.2 (by
      have := mul_mem (differential_order.uniformizer_power_in_A h (sub_nonneg.2 (m i))) (hm c ((IsLocalRing.residue_eq_zero_iff c).1 d))
      rwa [← mul_assoc, ← Units.val_mul, ← _root_.zpow_sub_one, sub_sub_cancel_left] at this)))
    (fun t a _ => G_le_submonoid (differential_order.G_map_ring_hom γ.two (torus_in_group_G a))) one_le_y_x y2)) (weight_dot_product_bound_algebraic_group_decomposition h e2 (differential_order.mapMatrix_preserves_root_group_frobenius_2 γ.two v1)))
  refine ⟨μ', ⟨_, cancellation_mod_three, hμ⟩, _, mem_G_of_mem_G_prime (differential_order.mapMatrix_preserves_root_group_frobenius_2 γ.two u1), unit_equiv_eigenvalue_shift γ.constant_direction_field r2 (differential_order.mapMatrix_preserves_root_group_frobenius_2 γ.two u1), _,
    mul_mem (mul_mem (differential_order.G_map_ring_hom γ.two s1) integer_matrix_one) matrix_left_inverse, ?_⟩
  rw [mul_assoc (u * s), map_mul, map_mul, map_mul, mul_assoc (_ * A.subtype.mapMatrix s), total_scale, ← mul_assoc, mul_assoc _ _ (H.nat_poly_bound_growth_bound_predicates μ ϖ),
    (map_preserves_algebraic_group_decomposition_5 A.subtype s2).nat_poly_bound_growth_bound_predicates hμ]
  simp only [mul_assoc]
theorem conjugation_preserves_weight_condition_p_adic_valuation_galois_2 (γ : unit_separated_ring H O.toSubring) (δ : differential_order.graded_hopf_algebra_structure H O.toSubring) (d : discrete_valuation_ring_with_uniformizer O ϖ) (m : ∀ i, H.wt i ⬝ᵥ μ ≤ 1)
    (w : parameter_conditions H Λ O.toSubring ϖ μ g) (f : strict_weight_vanishing H ν g) : parameter_conditions H Λ O.toSubring ϖ μ (H.nat_poly_bound_growth_bound_predicates ν ϖ * g * H.nat_poly_bound_growth_bound_predicates (-ν) ϖ) := by
  obtain ⟨-, h, d⟩ := d
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨μ', c, k, matrix_right_inverse, matrix_left_inverse, k', unit_shift_lemma, rfl⟩ := mul_comm_le_mul_pow_add γ δ h (fun a b => by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 (d.le b)
    exact (Units.inv_mul_cancel_left ϖ r.1).symm ▸ r.2) m ν w
  obtain ⟨s, s1, s2⟩ := γ.subring_equiv_conjugation c
  have f' := strict_weight_vanishing.mul (g := H.nat_poly_bound_growth_bound_predicates (-μ') ϖ) (diagonal_satisfies_weight_condition_p_adic_valuation_galois_2 _) ((matrix_left_inverse.action_preserves_membership (g_set_elements_are_units γ.constant_direction_field matrix_right_inverse)).mul f)
  rw [← Matrix.mul_assoc k⁻¹, ← Matrix.mul_assoc k⁻¹, (inverse_in_group γ.constant_direction_field matrix_right_inverse).2.2, Matrix.one_mul, ← Matrix.mul_assoc, H_inv_mul_self,
    Matrix.one_mul] at f'
  refine ⟨_, mul_mem (root_string_ratio_bound δ h matrix_right_inverse matrix_left_inverse) s1, _, mul_mem (inverse_in_group γ.constant_direction_field s1).1 (root_string_ratio_bound δ h unit_shift_lemma f'), ?_⟩
  rw [Matrix.mul_assoc _ s, s2]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc s, (inverse_in_group γ.constant_direction_field s1).2.1, Matrix.one_mul, ← Matrix.mul_assoc _ (H.nat_poly_bound_growth_bound_predicates μ' ϖ) (H.nat_poly_bound_growth_bound_predicates ν ϖ * _), add_apply_2,
    ← Matrix.mul_assoc _ (H.nat_poly_bound_growth_bound_predicates ν ϖ), add_apply_2, neg_add_cancel_comm]
end
theorem Loc.S.span_implies {p n : ℕ} {e : Loc p} {M : sq_matrix n e.K} (s : e.S M) {w : vec_2 n e.K} (h : M *ᵥ w = w) : w = 0 := funext fun i => by
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun k => e.w.V.valuation (w k)) ⟨i, Finset.mem_univ i⟩
  by_contra h0
  have h2 : 0 < e.w.V.valuation (w k) := ((Valuation.pos_iff _).2 fun z => h0 (Subtype.ext z)).trans_le (hk i (Finset.mem_univ _))
  refine (congrArg (fun x : e.K => e.w.V.valuation x) (congrFun h k)).not_lt ?_
  rw [mulVec, dotProduct, AddSubmonoidClass.coe_finset_sum]
  exact Valuation.map_sum_lt _ h2.ne' fun l _ => (e.w.V.valuation.map_mul _ _).trans_lt
    ((mul_le_mul_right (hk l (Finset.mem_univ _)) _).trans_lt (mul_lt_of_lt_one_left h2 (e.lower_tail_sup.2 (s k l))))
def inductive_sequence_property : Prop := universal_property_over_primes fun e _ => ∀ x b j : sq_matrix e.s.N e.K, x ∈ G e.H ⊤ ⊤ → x.map e.σ = x → b.map e.σ = b → j.map e.σ = j →
  Commute b x → Commute j x → e.full_theorem_hypotheses_bundle ⊤ e.μ b 1 → j ∈ G e.H ⊤ e.W.toSubring → ¬ separable_element x → ∃ h : ℕ → sq_matrix e.s.N e.K, ∀ i,
    (h i).map e.σ = h i ∧ e.full_theorem_hypotheses_bundle ⊤ e.μ b (h i) ∧ e.equivalence_mod_G (h i) (j * h i) ∧
    ∀ i', i < i' → ∀ g ∈ G e.H ⊤ ⊤, g.map e.σ = g → Commute g x → ¬ e.equivalence_mod_G (h i) (g * h i')
theorem parallelogram_law_norm (leaf_2 : loc_global_hypotheses) : inductive_sequence_property := fun s => by
  obtain ⟨c, c0, parameterized_level_map⟩ := s.hH.1.parameterized_level_map
  refine ⟨c, c0, fun p e twisted_eval_hom hc x b j x1 c0_prime_bound k_leq_R_bound delta_eq_difference card_le_two_pow_T h_main_implication weighted_assignment_eval delta_x_expansion_sum subgroup_finiteness_property_base => ?_⟩
  subst twisted_eval_hom
  have σ := e.hH.1
  have dvd_map := (leaf_2.2 p e).1
  have hϖ : e.ϖ.1 ∈ e.W.toSubring := dvd_map.2.1
  let F := RingHom.eqLocusField e.σ.toRingHom (RingHom.id _)
  have up : ∀ y : sq_matrix e.s.N e.K, y.map e.σ = y → ∃ y₀ : sq_matrix e.s.N F, y = y₀.map F.subtype := fun y h =>
    ⟨.of fun i j => ⟨y i j, congrFun (congrFun h i) j⟩, rfl⟩
  have cm : ∀ {y y' : sq_matrix e.s.N F}, Commute (y.map F.subtype) (y'.map F.subtype) → Commute y y' := fun h =>
    Matrix.map_injective F.subtype.injective (Matrix.map_mul.trans (h.eq.trans Matrix.map_mul.symm))
  have u : e.v.ν (c.factorial : ℂ)⁻¹ ≤ 1 := by
    rw [map_inv₀, e.nonunit_iff_valuation_lt_one (e.v.hp.1.coprime_iff_not_dvd.2 (mt e.v.hp.1.dvd_factorial.1 hc.not_ge)).symm, inv_one]
  obtain ⟨γ, δ⟩ := parameterized_level_map c le_rfl _ (isUnit_of_coprime_p e.W.toSubring c.factorial_ne_zero ((e.valuation_power_set_bound _).2 u))
  obtain ⟨x, rfl⟩ := up x c0_prime_bound
  obtain ⟨k₀, kappa_injective, ν, z, z0, p1, p2, two_pow_le_ack_three⟩ := existence_of_conjugating_element_and_fixed_vector (O := e.W.comap F.subtype) (parameterized_level_map c le_rfl _ (isUnit_of_coprime_p
    (e.W.comap F.subtype).toSubring c.factorial_ne_zero
    ((e.valuation_power_set_bound _).2 u))).2 (lie_condition_preserved_under_map _ ((existence_bound_constant σ _).G_is_in_domain x1)) (mt (separable_element.map _) subgroup_finiteness_property_base)
  have matrix_right_inverse : k₀.map F.subtype ∈ G e.H ⊤ e.W.toSubring := map_preserves_group_membership two_ne_zero.isUnit _ (fun _ h => h) kappa_injective
  have matrix_left_inverse : (k₀.map F.subtype).map e.σ = k₀.map F.subtype := Matrix.ext fun i j => (k₀ i j).2
  have q_bracket_bound : ∀ (i : ℕ) y, y.map e.σ = y → Commute y (x.map F.subtype) →
      strict_weight_vanishing e.H ((i : ℤ) • ν) (k₀.map F.subtype * y * (k₀.map F.subtype)⁻¹) := fun i y a b => by
    obtain ⟨y, rfl⟩ := up y a
    rw [← map_inv' (g_set_elements_are_units σ kappa_injective), ← Matrix.map_mul, ← Matrix.map_mul]
    refine fun a a' f => (p1 y (cm b)).map _ a a' ?_
    rw [dotProduct_smul, dotProduct_smul] at f
    exact lt_of_mul_lt_mul_left f i.cast_nonneg
  have pm_identity : ∀ i, (k₀.map F.subtype *ᵥ F.subtype ∘ z) i ≠ 0 → 0 < e.H.wt i ⬝ᵥ ν := fun i a => p2 i fun f => a
    ((RingHom.map_mulVec _ _ _ i).symm.trans (by rw [f, map_zero]))
  generalize k₀.map F.subtype = k at matrix_right_inverse matrix_left_inverse q_bracket_bound pm_identity
  obtain ⟨i0, i_two_ge_one, inv_gamma_mul_eq_one⟩ := inverse_in_group σ matrix_right_inverse
  have inv_apply_2 : ∀ ν, k⁻¹ * e.H.nat_poly_bound_growth_bound_predicates (-ν) e.ϖ * (e.H.nat_poly_bound_growth_bound_predicates ν e.ϖ * k) = 1 := fun ν => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ k, H_inv_mul_self, Matrix.one_mul, inv_gamma_mul_eq_one]
  have hσ : ∀ ν, (k⁻¹ * e.H.nat_poly_bound_growth_bound_predicates ν e.ϖ).map e.σ = k⁻¹ * e.H.nat_poly_bound_growth_bound_predicates ν e.ϖ := fun ν => Matrix.map_mul.trans (congrArg₂ _
    ((map_inv' (g_set_elements_are_units σ matrix_right_inverse) e.σ.toRingHom).trans (congrArg _ matrix_left_inverse)) ((phi_map_matrix_commutes e.σ.toRingHom ν e.ϖ).trans
      (congrArg _ (Units.ext (show e.σ e.ϖ.1 = e.ϖ.1 by rw [e.hϖ, map_natCast])))))
  refine ⟨fun i => k⁻¹ * e.H.nat_poly_bound_growth_bound_predicates (-((i : ℤ) • ν)) e.ϖ, fun i => ⟨hσ _, ⟨mul_mem (monotone_of_G le_rfl le_top i0) (torus_in_group_G (differential_order.mem_T _ _)), ?_⟩,
    ⟨_, root_string_ratio_bound δ hϖ (mul_mem (mul_mem matrix_right_inverse delta_x_expansion_sum) i0) (q_bracket_bound i j delta_eq_difference h_main_implication), ?_⟩, fun i' lt g g1 g2 eta2_over_eta3_cubed ⟨r, r1, r2⟩ => z0 ?_⟩⟩
  · obtain ⟨-, a, a1, a', a2, f⟩ := weighted_assignment_eval
    rw [inv_one, Matrix.one_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at f
    have := conjugation_preserves_weight_condition_p_adic_valuation_galois_2 (μ := e.μ) γ δ dvd_map (fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; omega)
      ⟨_, mul_mem matrix_right_inverse a1, _, mul_mem a2 i0, by rw [f]; simp only [Matrix.mul_assoc]⟩ (q_bracket_bound i b k_leq_R_bound card_le_two_pow_T)
    rw [hσ, inv_eq_right_inv (inv_apply_2 _)]
    simpa only [Matrix.mul_assoc] using this
  · rw [← Matrix.one_mul (j * _), ← inv_apply_2 ((i : ℤ) • ν)]
    simp only [Matrix.mul_assoc]
  · obtain ⟨g, rfl⟩ := up g g2
    have h1 : g.map F.subtype *ᵥ F.subtype ∘ z = F.subtype ∘ z := funext fun a => (RingHom.map_mulVec _ _ _ a).symm.trans
      (by rw [two_pow_le_ack_three g (lie_condition_preserved_under_map _ ((existence_bound_constant σ _).G_is_in_domain g1)) (cm eta2_over_eta3_cubed)]; rfl)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt lt
    let d : Fin e.s.N → e.K := fun a => if 0 < e.H.wt a ⬝ᵥ ν then (e.ϖ ^ ((m + 1) * e.H.wt a ⬝ᵥ ν)).1 else 0
    have h2 : diagonal d *ᵥ (e.H.nat_poly_bound_growth_bound_predicates ((i : ℤ) • ν) e.ϖ * k) *ᵥ F.subtype ∘ z =
        (e.H.nat_poly_bound_growth_bound_predicates (((i + m + 1 : ℕ) : ℤ) • ν) e.ϖ * k) *ᵥ F.subtype ∘ z := funext fun a => by
      simp only [← mulVec_mulVec, frobenius_lift_framework.graded_structure.nat_poly_bound_growth_bound_predicates, mulVec_diagonal, d]
      split_ifs with f
      · rw [← mul_assoc, ← Units.val_mul, ← _root_.zpow_add, dotProduct_smul, dotProduct_smul]
        congr 3
        push_cast
        simp only [smul_eq_mul]
        ring
      · rw [not_not.1 (mt (pm_identity a) f), mul_zero, mul_zero, mul_zero]
    have h3 := Loc.S.span_implies (Loc.S.mul (G_entries_in_A δ.two r1) (g' := diagonal d) fun a a' => by
      rw [diagonal_apply]
      simp only [d]
      split_ifs with f f'
      · rw [Units.val_zpow_eq_zpow_val, e.hϖ]
        refine lt_of_eq_of_lt (congrArg e.v.ν (map_zpow₀ e.K.subtype _ _)) ?_
        rw [map_zpow₀, map_natCast]
        exact zpow_lt_one₀ (e.v.ν.pos (Nat.cast_ne_zero.2 e.v.hp.1.ne_zero)) (e.lower_tail_sup.1 e.w.lt) (by positivity)
      all_goals simp) (w := (e.H.nat_poly_bound_growth_bound_predicates ((i : ℤ) • ν) e.ϖ * k) *ᵥ F.subtype ∘ z) (by
      rw [← mulVec_mulVec, h2, mulVec_mulVec, ← Matrix.one_mul r, ← mul_eq_one_comm.1 (inv_apply_2 ((i : ℤ) • ν)), Matrix.mul_assoc _ _ r,
        ← r2, Matrix.mul_assoc, Matrix.mul_assoc (g.map _), inv_apply_2, Matrix.mul_one, ← mulVec_mulVec, h1])
    suffices F.subtype ∘ z = 0 from funext fun a => F.subtype.injective (congrFun this a)
    rw [← one_mulVec (_ ∘ z), ← inv_apply_2 ((i : ℤ) • ν), ← mulVec_mulVec, h3, mulVec_zero]

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
