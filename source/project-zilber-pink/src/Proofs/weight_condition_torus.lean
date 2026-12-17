import Proofs.factorial_unit_jacobson
import Proofs.special_vector_subgroup
import Proofs.adic_fixed_point_matrix

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.automorphic_torus_weight
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition congruence_adic_lifting
open frobenius_lift_framework (graded_structure)
open Lie (is_good_transform)
open algebraic_group_decomposition (G T)
open algebraic_group_decomposition.special_vectors_and_weights (group_map_ring_hom_preserves_membership)

variable {n l m m' p c : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} {A B R R' : Type} [CommRing A] [CommRing B] [CommRing R]
  [CommRing R'] {g g' k P P' P'' : sq_matrix n A} {φ : A →+* A}
theorem is_unit_det_of_is_unit (h : IsUnit g) : IsUnit g.det := (isUnit_iff_isUnit_det g).1 h
theorem weight_condition_mul (a : is_good_transform H.L g) (b : is_good_transform H.L g') : is_good_transform H.L (g * g') := (bounded_mul_F (weight_condition_top_lattice_iff_field_extension.2 a) (weight_condition_top_lattice_iff_field_extension.2 b)).1
theorem weight_condition_inv (a : is_good_transform H.L g) : is_good_transform H.L g⁻¹ := (action_inverse_id (weight_condition_top_lattice_iff_field_extension.2 a)).1
theorem tor (γ : algebraic_group_decomposition.differential_order.graded_hopf_algebra_structure H A) (a : is_good_transform H.L g) (h : ∀ i j, g i j ≠ 0 → H.wt i = H.wt j) : g ∈ T H ⊤ :=
  γ.tor a.2 (mul_nonsing_inv _ (is_unit_det_of_is_unit a.1)) (fun i j e => by_contra fun z => e (sub_eq_zero.2 (h i j z))) fun _ => trivial
theorem diagonal_nonzero_weight_equal {d : Fin n → A} (i j) (h : diagonal d i j ≠ 0) : H.wt i = H.wt j := by_contra fun e => h (diagonal_apply_ne _ fun z => e (z ▸ rfl))
theorem weight_condition_ring_map {f : A →+* B} (i : Function.Injective f) (h : L.parabolic_automorphism_structure H.L (g.map f)) : L.parabolic_automorphism_structure H.L g := fun x => Matrix.map_injective i (by
  simpa only [Matrix.map_mul, ← map_ad_map, phi_mul_vec_compat] using h (f ∘ x))
theorem zmod_matrix_equiv_iff {I : Ideal A} : algebraic_group_decomposition.comparison_condition I g g' ↔ g.map (Ideal.Quotient.mk I) = g'.map (Ideal.Quotient.mk I) :=
  (forall₂_congr fun _ _ => Ideal.Quotient.eq.symm).trans Matrix.ext_iff
theorem map_one_eq_one_congruence_adic_lifting (f : A →+* B) : (1 : sq_matrix n A).map f = 1 := Matrix.map_one _ (map_zero f) (map_one f)
theorem group_image_subring_map (f : A →+* B) [IsLocalHom f] (s : Function.Surjective f) (h2 : IsUnit (2 : A)) :
    G H Λ (⊤ : Subring B) ≤ (G H Λ (⊤ : Subring A)).map f.mapMatrix :=
  sup_le (algebraic_group_decomposition.t_upper_bound fun ν u _ _ => by
    obtain ⟨a, e⟩ := s u
    exact ⟨_, algebraic_group_decomposition.torus_in_group_G (algebraic_group_decomposition.unit_action_in_T ν (u := (isUnit_of_map_unit f a (e ▸ u.isUnit)).unit) trivial trivial),
      (algebraic_group_decomposition.phi_map_matrix_commutes f ν _).trans (congrArg _ (Units.ext e))⟩) (algebraic_group_decomposition.upper_monotone_in_level fun i a b r _ => by
    obtain ⟨r, rfl⟩ := s r
    exact ⟨_, algebraic_group_decomposition.root_elem_in_group_G a b trivial, algebraic_group_decomposition.map_x_component f h2 i r⟩)
theorem torus_elements_commute {S S' : Subring A} (a : g ∈ T H S) (b : g' ∈ T H S') : g * g' = g' * g := by
  obtain ⟨_, rfl⟩ := algebraic_group_decomposition.torus_element_is_diagonal a
  obtain ⟨_, rfl⟩ := algebraic_group_decomposition.torus_element_is_diagonal b
  exact commute_diagonal _ _
theorem diagonal_satisfies_relation (d : Fin n → A) : strict_weight_vanishing H μ (diagonal d) := fun _ _ h => diagonal_apply_ne _ fun e => h.ne (e ▸ rfl)
theorem isometry_composition (h : commutes_with_all_tovs φ P P' g) (k : commutes_with_all_tovs φ P' P'' g') : commutes_with_all_tovs φ P P'' (g' * g) := by
  rw [commutes_with_all_tovs, ← mul_assoc, k, mul_assoc, h, Matrix.map_mul, mul_assoc]
theorem isometry_inverse (u : g * g' = 1) (h : commutes_with_all_tovs φ P P' g) : commutes_with_all_tovs φ P' P g' := by
  rw [commutes_with_all_tovs, ← mul_one (_ * P'), ← u, mul_assoc, ← mul_assoc P', h, ← mul_assoc, ← mul_assoc, ← Matrix.map_mul, mul_eq_one_comm.1 u,
    map_one_eq_one_congruence_adic_lifting, one_mul]
theorem exists_zero_weight_index (σ : algebraic_group_decomposition.Std H) {i} (h : H.wt i ≠ 0) : ∃ j, H.wt j = 0 := by
  obtain ⟨a, -⟩ := Function.ne_iff.1 h
  obtain ⟨j, e⟩ := Finset.card_pos.1 (σ.rank.symm ▸ a.pos)
  exact ⟨j, (Finset.mem_filter.1 e).2⟩

section
variable {F : Type} [Field F] {O : ValuationSubring F} {s : sq_matrix n F}
theorem eigenspace_fixed_point_trivial (κ : minimal_idempotent_structure H c) (u : IsUnit (c.factorial : O)) (lb : ∀ η ∈ T H (⊤ : Subring F), (∀ i, H.wt i ≠ 0 → ∃ b ∈ O, b * (η i i - 1) = 1) →
      ∀ g ∈ G H ⊤ (⊤ : Subring F), ∀ k ∈ G H ⊤ O.toSubring, η * g = g * k → ∃ t ∈ T H (⊤ : Subring F), ∀ i j, (t * g) i j ∈ O ∧ (t * g)⁻¹ i j ∈ O)
    (hs : s ∈ G H ⊤ ⊤) {x : sq_matrix n O} (a : is_good_transform H.L x) {d : Fin n → O} (v : ∀ i, H.wt i ≠ 0 → IsUnit (d i - 1))
    (e : (diagonal d).map O.subtype * s = s * x.map O.subtype) :
    ∃ t ∈ T H (⊤ : Subring F), ∃ k ∈ G H ⊤ (⊤ : Subring O), k.map O.subtype = t * s ∧ diagonal d * k = k * x := by
  obtain ⟨γ, δ⟩ := κ.parameterized_level_map F (factorial_isUnit_map u O.subtype)
  have as := γ.G_is_in_domain hs
  have formal_derivative_coeffwise : (diagonal d).map O.subtype ∈ T H ⊤ := tor δ (by
    rw [← mul_nonsing_inv_cancel_right s (Matrix.map _ _) (is_unit_det_of_is_unit as.1), e]; exact weight_condition_mul (weight_condition_mul as (invertibility_preserved_under_map a _)) (weight_condition_inv as)) (by
    rw [diagonal_map (map_zero _)]; exact diagonal_nonzero_weight_equal)
  have g_elem_2 := κ.loc O u x a F O.subtype (by
    rw [← nonsing_inv_mul_cancel_left s (Matrix.map _ _) (is_unit_det_of_is_unit as.1), ← e]; exact mul_mem (inverse_in_group γ.tohypothesis_structure_nonzero_weights hs) (mul_mem (algebraic_group_decomposition.torus_in_group_G formal_derivative_coeffwise) hs))
  obtain ⟨t, ht, h⟩ := lb _ formal_derivative_coeffwise (fun i z => let ⟨b, w⟩ := (v i z).exists_left_inv
    ⟨b, b.2, by simpa using congrArg O.subtype w⟩) s hs _ (group_map_ring_hom_preserves_membership O.subtype (κ.parameterized_level_map O u).1.two (fun a _ => a.2) g_elem_2) e
  have identity_germ := mul_mem (algebraic_group_decomposition.torus_in_group_G ht) hs
  have approx_of_leq_R := γ.G_is_in_domain identity_germ
  have i := O.subtype_injective
  refine ⟨t, ht, of fun i j => ⟨_, (h i j).1⟩, κ.loc O u _ ⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse
    (B := of fun i j => ⟨_, (h i j).2⟩) (Matrix.map_injective i ?_)), weight_condition_ring_map i approx_of_leq_R.2⟩ F O.subtype identity_germ, rfl, Matrix.map_injective i ?_⟩
  · exact Matrix.map_mul.trans ((mul_nonsing_inv _ (is_unit_det_of_is_unit approx_of_leq_R.1)).trans (map_one_eq_one_congruence_adic_lifting _).symm)
  · refine Matrix.map_mul.trans (Eq.trans ?_ Matrix.map_mul.symm)
    change _ * (t * s) = t * s * _
    rw [← mul_assoc, torus_elements_commute formal_derivative_coeffwise ht, mul_assoc, e, mul_assoc]
end
theorem diagonal_conjugation_factorization_automorphic_torus_weight_3 [IsLocalRing A] [IsDomain B] (κ : minimal_idempotent_structure H c) (u : IsUnit (c.factorial : A)) {I : Ideal A} (m : I.IsMaximal) {ι : A →+* B}
    (i : Function.Injective ι) {ρ : B →+* A ⧸ I} (r : ρ.comp ι = Ideal.Quotient.mk I)
    (reg : ∀ t₀ ∈ T H (⊤ : Subring A), (∀ i, H.wt i ≠ 0 → IsUnit (t₀ i i - 1)) → ∀ g ∈ G H ⊤ (⊤ : Subring A), algebraic_group_decomposition.comparison_condition I g t₀ →
      ∃ k ∈ G H ⊤ (⊤ : Subring A), ∃ t ∈ T H (⊤ : Subring A), algebraic_group_decomposition.comparison_condition I k 1 ∧ k * g = t * k)
    (a : is_good_transform H.L g) {d : Fin n → A} (v : ∀ i, H.wt i ≠ 0 → IsUnit (d i - 1)) (v' : ∀ i j, H.wt i ≠ H.wt j → IsUnit (d i - d j))
    {k : sq_matrix n B} (hk : k ∈ G H ⊤ ⊤) (e : (diagonal d).map ι * k = k * g.map ι) :
    diagonal d ∈ T H ⊤ ∧ ∃ ε ∈ G H ⊤ (⊤ : Subring A), ∃ t ∈ T H (⊤ : Subring B), ε.map ι = t * k := by
  obtain ⟨γ, δ⟩ := κ.parameterized_level_map A u
  obtain ⟨γ', δ'⟩ := κ.parameterized_level_map B (factorial_isUnit_map u ι)
  have : IsLocalHom (Ideal.Quotient.mk I) := IsLocalRing.eq_maximalIdeal m ▸ inferInstanceAs (IsLocalHom (IsLocalRing.residue A))
  have ack_monotone_add := γ'.G_is_in_domain hk
  have h_pi_val_discrete := is_unit_det_of_is_unit ack_monotone_add.1
  have formal_derivative_coeffwise : diagonal d ∈ T H ⊤ := tor δ ⟨(isUnit_iff_isUnit_det _).2 (by
    have := congrArg det e
    rw [det_mul, det_mul, mul_comm, h_pi_val_discrete.mul_right_inj] at this
    exact i ((ι.map_det _).trans (this.trans (ι.map_det _).symm)) ▸ is_unit_det_of_is_unit a.1), weight_condition_ring_map i (by
    rw [← mul_nonsing_inv_cancel_right k (Matrix.map _ _) h_pi_val_discrete, e]; exact (weight_condition_mul (weight_condition_mul ack_monotone_add (invertibility_preserved_under_map a _)) (weight_condition_inv ack_monotone_add)).2)⟩ diagonal_nonzero_weight_equal
  obtain ⟨y, hy, (w : y.map _ = _)⟩ := group_image_subring_map _ Ideal.Quotient.mk_surjective γ.two (group_map_ring_hom_preserves_membership ρ γ'.two (fun _ _ => trivial) hk)
  have ay := γ.G_is_in_domain hy
  have mm : ∀ z : sq_matrix n A, (z.map ι).map ρ = z.map (Ideal.Quotient.mk I) := fun z => r ▸ rfl
  have e1 : (y * g * y⁻¹).map (Ideal.Quotient.mk I) = (diagonal d).map (Ideal.Quotient.mk I) := by
    rw [Matrix.map_mul, Matrix.map_mul, w, ← mm g, ← Matrix.map_mul, ← e, Matrix.map_mul, mm, ← w, mul_assoc, ← Matrix.map_mul,
      mul_nonsing_inv _ (is_unit_det_of_is_unit ay.1), map_one_eq_one_congruence_adic_lifting, mul_one]
  obtain ⟨z, hz, t, ht, integer_matrix_one, e2⟩ := reg _ formal_derivative_coeffwise (fun i h => diagonal_apply_eq d i ▸ v i h) _ (by
    letI := Ideal.Quotient.field I
    refine κ.loc A u _ (weight_condition_mul (weight_condition_mul ay a) (weight_condition_inv ay)) _ (Ideal.Quotient.mk I) ?_
    rw [e1]; exact group_map_ring_hom_preserves_membership _ γ.two (fun _ _ => trivial) (algebraic_group_decomposition.torus_in_group_G formal_derivative_coeffwise)) (zmod_matrix_equiv_iff.2 e1)
  obtain ⟨t, rfl⟩ := algebraic_group_decomposition.torus_element_is_diagonal ht
  have g_inverse_lipschitz : (z * y).map ι * k⁻¹ * (diagonal d).map ι = (diagonal t).map ι * ((z * y).map ι * k⁻¹) := by
    rw [← mul_assoc, ← Matrix.map_mul, ← mul_assoc, ← e2, mul_assoc z, nonsing_inv_mul_cancel_right _ _ (is_unit_det_of_is_unit ay.1), ← mul_assoc,
      Matrix.map_mul (M := g), mul_assoc, mul_assoc, ← nonsing_inv_mul_cancel_left k (g.map ι) h_pi_val_discrete, ← e, mul_assoc,
      mul_nonsing_inv_cancel_right _ _ h_pi_val_discrete]
  have eventually_property_c_at_top : ((z * y).map ι * k⁻¹).map ρ = 1 := by
    rw [Matrix.map_mul, mm, Matrix.map_mul, zmod_matrix_equiv_iff.1 integer_matrix_one, map_one_eq_one_congruence_adic_lifting, one_mul, w, ← Matrix.map_mul, mul_nonsing_inv _ h_pi_val_discrete, map_one_eq_one_congruence_adic_lifting]
  refine ⟨formal_derivative_coeffwise, _, mul_mem hz hy, _, tor δ' (weight_condition_mul (invertibility_preserved_under_map (γ.G_is_in_domain (mul_mem hz hy)) ι) (weight_condition_inv ack_monotone_add)) fun a b h => ?_,
    (nonsing_inv_mul_cancel_right _ _ h_pi_val_discrete).symm⟩
  generalize (z * y).map ι * k⁻¹ = M at g_inverse_lipschitz eventually_property_c_at_top h
  have bounded_height_and_index_main_implication : ∀ a b, M a b ≠ 0 → d b = t a := fun a b h => i (mul_left_cancel₀ h (by
    simpa [diagonal_map (map_zero ι), mul_comm] using congrFun₂ g_inverse_lipschitz a b))
  by_contra f
  have := v' a b f
  rw [bounded_height_and_index_main_implication a b h, bounded_height_and_index_main_implication a a fun z => by simpa [z] using congrFun₂ eventually_property_c_at_top a a, sub_self] at this
  exact not_isUnit_zero this

section
variable {q : Fin m → Fin n} (i : Function.Injective q) (w : ∀ a, -1 ≤ H.wt a ⬝ᵥ μ) (r : ∀ a, a ∈ Set.range q ↔ H.wt a ⬝ᵥ μ = -1)
include i w r
theorem low_sum_eq (f : strict_weight_vanishing H μ g) (v : vec_2 n A) (j) : ∑ a, g (q j) a * v a = ∑ a, g (q j) (q a) * v (q a) :=
  (Fintype.sum_of_injective q i _ _ (fun a h => by
    rw [f _ _ (((r _).1 ⟨j, rfl⟩).trans_lt ((w a).lt_of_ne' (mt (r a).2 h))), zero_mul]) fun _ => rfl).symm
theorem fromBlocks_mul (f : strict_weight_vanishing H μ g) : (g * g').submatrix q q = g.submatrix q q * g'.submatrix q q :=
  Matrix.ext fun a b => low_sum_eq i w r f (fun c => g' c (q b)) a
theorem submatrix_determinant_unit {d : Fin n → A} (f : strict_weight_vanishing H μ k) (f' : strict_weight_vanishing H μ g) (u : IsUnit (k * g)) (v : ∀ a, H.wt a ≠ 0 → IsUnit (d a - 1))
    (e : k * g' = diagonal d * (k * g)) : IsUnit (g'.submatrix q q - g.submatrix q q).det := by
  refine isUnit_of_mul_isUnit_right (x := (k.submatrix q q).det) ?_
  rw [← det_mul, mul_sub, ← fromBlocks_mul i w r f, ← fromBlocks_mul i w r f, e, fromBlocks_mul i w r (diagonal_satisfies_relation d), ← sub_one_mul, det_mul,
    submatrix_diagonal _ _ i, ← diagonal_one, diagonal_sub, det_diagonal]
  refine (IsUnit.prod_univ_iff.2 fun a => v _ fun z => ?_).mul (isUnit_det_of_right_inverse (B := (k * g)⁻¹.submatrix q q) ?_)
  · simpa [z] using (r _).1 ⟨a, rfl⟩
  · rw [← fromBlocks_mul i w r (relation_mul_limit_integral_valuation f f'), mul_nonsing_inv _ (is_unit_det_of_is_unit u), submatrix_one _ i]
end
theorem global_lift_condition (γ : filtration_structure_filtration_weight_decomposition.hypothesis_structure_nonzero_weights H μ A) {a : matrix_inverse_data n m R} {b : matrix_inverse_data n m' R'} {d x y} (h : derivation_compatibility_condition_p_adic_valuation_galois_2 H a b d x y g) (u : is_good_transform H.L g) (f : strict_weight_vanishing H μ g) {i}
    (z : H.wt i ⬝ᵥ μ = -1) : (∑ j, d (y (b.t j)) • fun c => y (b.A j c)) i = (g *ᵥ ∑ j, d (x (a.t j)) • fun c => x (a.A j c)) i := by
  rw [derivation_compatibility_condition_p_adic_valuation_galois_2, u.2, ← eq_sub_iff_add_eq, ← sub_mul, ← L.ad_subtractive_simultaneous_diagonalization_lie] at h
  by_contra e
  have : 0 ≤ H.wt i ⬝ᵥ μ := γ.e2_matrix_product (iff_nonneg.1 (cancel_2 f (is_unit_det_of_is_unit u.1).isRegular
    fun a b t => (congrFun₂ h a b).symm.trans ((congrArg d (f a b t)).trans (map_zero d)))) i (sub_ne_zero.2 e)
  omega

end almost_complex_lattice_automorphic.pade_approximation_main.automorphic_torus_weight
