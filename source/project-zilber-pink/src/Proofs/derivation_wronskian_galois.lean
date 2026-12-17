import Proofs.equivariant_evaluation_structure
import Proofs.frobenius_valuation_filtration

set_option autoImplicit false

noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.dc_condition
open Matrix almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift

abbrev derivation_basis_derivation_wronskian_galois_invariance (n : ℕ) (F : Type) [Field F] := Module.Basis (Fin n) F (Derivation ℤ F F)

theorem derivation_linear_combination_apply_derivation_wronskian_galois_invariance {F : Type} [Field F] {n : ℕ} (c : Fin n → F) (D : Fin n → Derivation ℤ F F) (x : F) :
    (∑ a, c a • D a) x = ∑ a, c a * D a x :=
  (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℤ) (A := F) (M := F)) _ _) x).trans (Finset.sum_apply ..)

theorem extend_derivations_algebraic_extension {F F' : Type} [Field F] [Field F'] [CharZero F] [Algebra F F'] [Algebra.IsAlgebraic F F'] {n : ℕ}
    (d : derivation_basis_derivation_wronskian_galois_invariance n F) (t : Fin n → F) (ht : (of fun a b => d a (t b)).det ≠ 0) :
    ∃ D : derivation_basis_derivation_wronskian_galois_invariance n F', ∀ a x, D a (algebraMap F F' x) = algebraMap F F' (d a x) := by
  have : CharZero F' := charZero_of_injective_algebraMap (algebraMap F F').injective
  have ex : ∀ a, ∃ D : Derivation ℤ F' F', ∀ x, D (algebraMap F F' x) = algebraMap F F' (d a x) := fun a => by
    obtain ⟨ψ, hψ⟩ := existence_large_set.is_derivation_subring_filter_adjoin.hom (i := algebraMap F F') (δ := fun x => algebraMap F F' (d a x))
      ⟨by simp, fun x y => by simp [mul_comm]⟩
    obtain ⟨D, h1, h2⟩ := existence_large_set.ring_hom_extension_integral (algebraMap F F').injective ψ fun x => (hψ x).1
    exact ⟨.mk' (AddMonoidHom.mk' D h1.1).toIntLinearMap fun x y => (h1.2 x y).trans (by simp [mul_comm]),
      fun x => (h2 x).trans (hψ x).2⟩
  choose D hD using ex
  have u : (of fun a b => D a (algebraMap F F' (t b))).det ≠ 0 := by
    simp only [hD]
    exact ((algebraMap F F').map_det _).symm.trans_ne ((map_ne_zero _).2 ht)
  have kill : ∀ δ : Derivation ℤ F' F', (∀ b, δ (algebraMap F F' (t b)) = 0) → δ = 0 := fun δ z => Derivation.ext fun y =>
    existence_large_set.is_derivation_subring_filter_adjoin.integrality_transfer_through_injective_map (A := F) (i := RingHom.id F') (δ := δ) ⟨map_add δ, fun a b => by simp [mul_comm]⟩ Function.injective_id
      (fun x => (Module.forall_dual_apply_eq_zero_iff F _).1 fun l => by
        have e := d.sum_repr (l.compDer (δ.compAlgebraMap F))
        have := eq_zero_of_vecMul_eq_zero ht (v := d.repr (l.compDer (δ.compAlgebraMap F))) (funext fun b =>
          ((derivation_linear_combination_apply_derivation_wronskian_galois_invariance _ _ _).symm.trans (DFunLike.congr_fun e (t b))).trans ((congrArg l (z b)).trans (map_zero l)))
        exact (DFunLike.congr_fun e x).symm.trans (by simp [this])) (Algebra.IsAlgebraic.isAlgebraic y)
  refine ⟨.mk (v := D) (Fintype.linearIndependent_iff.2 fun c e => congrFun (eq_zero_of_vecMul_eq_zero u (funext fun b =>
    (derivation_linear_combination_apply_derivation_wronskian_galois_invariance _ _ _).symm.trans (DFunLike.congr_fun e (algebraMap F F' (t b)))))) fun δ _ => (Submodule.mem_span_range_iff_exists_fun _).2
      ⟨(fun b => δ (algebraMap F F' (t b))) ᵥ* (of fun a b => D a (algebraMap F F' (t b)))⁻¹, sub_eq_zero.1 (kill _ fun b => ?_)⟩,
    fun a x => by rw [Module.Basis.mk_apply, hD]⟩
  rw [Derivation.sub_apply, derivation_linear_combination_apply_derivation_wronskian_galois_invariance, sub_eq_zero]
  exact congrFun ((vecMul_vecMul _ _ _).trans (by rw [nonsing_inv_mul _ u.isUnit, vecMul_one])) b

theorem derivation_wronskian_ring_equiv_scaling {F : Type} [Field F] {n : ℕ} (D : derivation_basis_derivation_wronskian_galois_invariance n F) (π : F ≃+* F) :
    ∃ c, ∀ t : Fin n → F, π (of fun a b => D a (t b)).det = c * (of fun a b => D a (π (t b))).det := by
  have ex : ∀ a, ∃ E : Derivation ℤ F F, ∀ x, E (π x) = π (D a x) := fun a =>
    ⟨.mk' (AddMonoidHom.mk' (fun x => π (D a (π.symm x))) (by simp)).toIntLinearMap fun x y => by simp,
      fun x => congrArg (fun y => π (D a y)) (π.symm_apply_apply x)⟩
  choose E hE using ex
  refine ⟨(of fun a r => D.repr (E a) r).det, fun t => (π.map_det _).trans ?_⟩
  rw [← det_mul]
  exact congrArg det (Matrix.ext fun a b => (hE a _).symm.trans ((DFunLike.congr_fun (D.sum_repr (E a)) (π (t b))).symm.trans (derivation_linear_combination_apply_derivation_wronskian_galois_invariance ..)))

theorem galois_prime_element_existence (T : structure_equiv_lift) (g : T.G) : ∃ π : T.F ≃+* T.F, ∀ a, T.φ (π a) = T.ext (T.ρ g).toRingEquiv (T.φ a) := by
  have k : ∀ a, ∃ j f f', T.cyclic_vector_property_cartan_subalgebra_spectral j f ∧ T.cyclic_vector_property_cartan_subalgebra_spectral j f' ∧ T.φ a = T.ι f / T.ι f' := fun a => (T.range_characterization_of_embedding _).1 ⟨a, rfl⟩
  have ex : ∀ a, ∃ b, T.φ b = T.ext (T.ρ g).toRingEquiv (T.φ a) := fun a =>
    let ⟨j, f, f', p, q, e⟩ := k a
    (T.range_characterization_of_embedding _).2 ⟨j, _, _, rho_invariant p, rho_invariant q, by rw [e, map_div₀, ext_iota_commutes, ext_iota_commutes]; rfl⟩
  choose π e using ex
  let π' : T.F →+* T.F := ⟨⟨⟨π, T.φ.injective (by simp [e])⟩, fun a b => T.φ.injective (by simp [e])⟩,
    T.φ.injective (by simp [e]), fun a b => T.φ.injective (by simp [e])⟩
  refine ⟨.ofBijective π' ⟨π'.injective, fun a => ?_⟩, e⟩
  obtain ⟨j, f, f', p, q, c⟩ := k a
  obtain ⟨b, t⟩ := (T.range_characterization_of_embedding _).2 ⟨j, _, _, rho_invariant (g := g⁻¹) p, rho_invariant (g := g⁻¹) q, rfl⟩
  exact ⟨b, T.φ.injective ((e b).trans (by
    rw [t, c, map_div₀, ext_iota_commutes, ext_iota_commutes]; exact congrArg₂ (T.ι · / T.ι ·) (rho_inv g f) (rho_inv g f')))⟩

theorem main_property_from_wronskian_and_equivariance (T : structure_equiv_lift) (t₀ : Fin T.n → T.F) (n : (of fun a b => T.d a (t₀ b)).det ≠ 0) (k : ∀ g t', (∀ b, T.φ (t' b) =
    T.ext (T.ρ g).toRingEquiv (T.φ (t₀ b))) → T.atom_2 t' = T.ext (T.ρ g).toRingEquiv (T.atom_2 t₀)) : T.galois_invariance_graded_algebra_evaluation_complex := fun g => by
  refine ⟨fun a x => (congrArg (T.ev x) ((T.ρ g).commutes a)).trans ((T.ev x).commutes a), fun j f => rho_invariant, fun t t' e => ?_⟩
  obtain ⟨π, p⟩ := galois_prime_element_existence T g
  obtain ⟨c, q⟩ := derivation_wronskian_ring_equiv_scaling T.d π
  obtain rfl : t' = fun b => π (t b) := funext fun b => T.φ.injective ((e b).trans (p _).symm)
  have := k g _ fun b => p (t₀ b)
  have n' := pow_ne_zero T.k ((map_ne_zero T.φ).2 (right_ne_zero_of_mul ((q t₀).symm.trans_ne ((map_ne_zero π).2 n))))
  simp only [atom_2, map_mul, map_pow, ← p, q, mul_pow, ← mul_assoc] at this ⊢
  rw [mul_right_cancel₀ n' this]

theorem integral_elem_maps_into_valuation_subring {R H K : Type} [CommRing R] [CommRing H] [Algebra R H] [Field K] (δ : H →+* K) (U : ValuationSubring K)
    (k : ∀ r, δ (algebraMap R H r) ∈ U) {f : H} (i : IsIntegral R f) : δ f ∈ U := by
  let _ := (δ.comp (algebraMap R H)).toAlgebra
  exact cell_lifting_data.T.integral_element_in_valuation_subring_valuation_galois_descent (i.map_of_comp_eq (RingHom.id R) δ rfl) U k

variable {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex}

theorem restrict_upper (I : Fin (T.n + 1) → m.κ) : ∃ t : Fin T.n → T.F, ∀ b, T.φ (t b) = T.ι (m.z (I b.succ)) / T.ι (m.z (I 0)) :=
  Classical.skolem.1 fun b => (T.range_characterization_of_embedding _).2 ⟨1, _, _, m.integer_matrix_one _, m.integer_matrix_one _, rfl⟩

theorem exists_nonzero_wronskian_basis (m : T.main_structure_graded_algebra_evaluation_complex) : ∃ t : Fin T.n → T.F, (of fun a b => T.d a (t b)).det ≠ 0 := by
  obtain ⟨x⟩ := evaluation_structure_derivation_wronskian_galois_invariance.space_nonempty T
  obtain ⟨I, n, -⟩ := m.derivative_injectivity x
  refine (restrict_upper I).imp fun t e z => n ?_
  have := m.jac I t e
  rw [atom_2, z, zero_pow T.kpos.ne', mul_zero, map_zero, mul_zero, mul_zero, map_eq_zero_iff _ local_inclusion_map_is_injective_graded_algebra_evaluation_complex] at this
  simp [this]

namespace evaluation_structure_derivation_wronskian_galois_invariance
variable (h : evaluation_structure_derivation_wronskian_galois_invariance m)
abbrev saturation_set := FractionRing h.lie_algebra_data
abbrev fin_sum_inclusion : h.lie_algebra_data →+* h.saturation_set := algebraMap _ _
abbrev valuation_structure_valuation_growth_bounds_2 (j : ℕ) (f : h.lie_algebra_data) : Prop := parabolic_automorphism_structure j (h.evaluation_map_composed · f)

theorem valuation_condition_multiplicative {j j' f f'} (a : h.valuation_structure_valuation_growth_bounds_2 j f) (b : h.valuation_structure_valuation_growth_bounds_2 j' f') : h.valuation_structure_valuation_growth_bounds_2 (j + j') (f * f') := fun s x => by
  simp only [map_mul, a s x, b s x]; ring

theorem eval_rename_row_scaling (f : T.R) (x : T.X) : h.evaluation_map_composed x (algebraMap T.R h.lie_algebra_data f) = T.ev x f :=
  h.ev_algebraMap_eq_ev f x

theorem algebra_map_val_eq {j f} (a : T.cyclic_vector_property_cartan_subalgebra_spectral j f) : h.valuation_structure_valuation_growth_bounds_2 j (algebraMap T.R h.lie_algebra_data f) := fun s x => by
  simpa only [eval_rename_row_scaling] using a s x

theorem algebra_map_injective_evaluation_algebra_structure : Function.Injective (algebraMap T.R h.lie_algebra_data) :=
  fun _ _ e => FaithfulSMul.algebraMap_injective T.R h.H (congrArg Subtype.val e)

def iterated_twist : Subfield h.saturation_set where
  carrier := {a | ∃ j f g, h.valuation_structure_valuation_growth_bounds_2 j f ∧ h.valuation_structure_valuation_growth_bounds_2 j g ∧ a = h.fin_sum_inclusion f / h.fin_sum_inclusion g}
  mul_mem' := fun ⟨_, _, _, a, b, e⟩ ⟨_, _, _, a', b', e'⟩ =>
    ⟨_, _, _, h.valuation_condition_multiplicative a a', h.valuation_condition_multiplicative b b', by rw [e, e', map_mul, map_mul, div_mul_div_comm]⟩
  one_mem' := ⟨0, 1, 1, fun _ _ => by simp, fun _ _ => by simp, by simp⟩
  zero_mem' := ⟨0, 0, 0, fun _ _ => by simp, fun _ _ => by simp, by simp⟩
  neg_mem' := fun ⟨j, f, g, a, b, e⟩ => ⟨j, -f, g, fun s x => by simpa using a s x, b, by rw [e, map_neg, neg_div]⟩
  inv_mem' := fun _ ⟨j, f, g, a, b, e⟩ => ⟨j, g, f, b, a, by rw [e, inv_div]⟩
  add_mem' := fun ⟨j, f, g, a, b, e⟩ ⟨j', f', g', a', b', e'⟩ => by
    by_cases z : h.fin_sum_inclusion g = 0
    · exact ⟨j', f', g', a', b', by rw [e, z, div_zero, zero_add, e']⟩
    by_cases z' : h.fin_sum_inclusion g' = 0
    · exact ⟨j, f, g, a, b, by rw [e', z', div_zero, add_zero, e]⟩
    exact ⟨_, f * g' + g * f', _, fun s x => by simp only [map_add, h.valuation_condition_multiplicative a b' s x, h.valuation_condition_multiplicative b a' s x, mul_add],
      h.valuation_condition_multiplicative b b', by rw [e, e', div_add_div _ _ z z', map_add, map_mul, map_mul, map_mul]⟩
def matrix_update_algebra_hom : T.Ω →+* h.saturation_set := IsFractionRing.lift (g := h.fin_sum_inclusion.comp (algebraMap T.R h.lie_algebra_data)) 
  ((IsFractionRing.injective h.lie_algebra_data h.saturation_set).comp h.algebra_map_injective_evaluation_algebra_structure)

theorem lift_commutes_with_evaluation_algebra_structure (f : T.R) : h.matrix_update_algebra_hom (T.ι f) = h.fin_sum_inclusion (algebraMap T.R h.lie_algebra_data f) :=
  IsFractionRing.lift_algebraMap _ f

theorem phi_maps_into_subfield (a : T.F) : h.matrix_update_algebra_hom (T.φ a) ∈ h.iterated_twist :=
  let ⟨j, _, _, p, q, e⟩ := (T.range_characterization_of_embedding _).1 ⟨a, rfl⟩
  ⟨j, _, _, h.algebra_map_val_eq p, h.algebra_map_val_eq q, (congrArg h.matrix_update_algebra_hom e).trans ((map_div₀ _ _ _).trans (congrArg₂ _ (h.lift_commutes_with_evaluation_algebra_structure _) (h.lift_commutes_with_evaluation_algebra_structure _)))⟩

instance : Algebra T.F h.iterated_twist := ((h.matrix_update_algebra_hom.comp T.φ).codRestrict h.iterated_twist h.phi_maps_into_subfield).toAlgebra

theorem is_algebraic_evaluation_algebra_structure : Algebra.IsAlgebraic T.F h.iterated_twist := ⟨fun ⟨_, j, f, g, a, b, rfl⟩ => by
  obtain ⟨γ, g1, g2, -⟩ := h.indicator_nnreal_module_map_teichmuller
  obtain ⟨K, _, i, κ, hκ⟩ : ∃ (K : Type) (_ : Field K) (i : h.H →+* K) (κ : h.saturation_set →+* K), ∀ f, κ (h.fin_sum_inclusion f) = i f.1 :=
    ⟨FractionRing h.H, _, algebraMap _ _, IsFractionRing.lift (g := (algebraMap h.H (FractionRing h.H)).comp h.lie_algebra_data.val.toRingHom)
      ((IsFractionRing.injective h.H _).comp Subtype.val_injective), IsFractionRing.lift_algebraMap _⟩
  let _ : Algebra T.F K := (κ.comp (h.matrix_update_algebra_hom.comp T.φ)).toAlgebra
  have n : i (algebraMap T.R h.H T.ν) ≠ 0 := (hκ (algebraMap T.R _ T.ν)).symm.trans_ne
    ((map_ne_zero κ).2 ((h.lift_commutes_with_evaluation_algebra_structure _).symm.trans_ne ((map_ne_zero _).2 ((map_ne_zero_iff _ local_inclusion_map_is_injective_graded_algebra_evaluation_complex).2 T.nu_nonzero_parabolic.1))))
  have k : ∀ f, h.valuation_structure_valuation_growth_bounds_2 j f → IsIntegral T.F (i f.1 * (i (algebraMap T.R h.H T.ν))⁻¹ ^ j) := fun f a => cell_lifting_data.T.integral_criterion_via_valuation_subrings_valuation_galois_descent fun U u => by
    have := integral_elem_maps_into_valuation_subring ((Polynomial.eval₂RingHom i (i (algebraMap T.R h.H T.ν))⁻¹).comp γ) U (fun r => by
      rw [RingHom.comp_apply, g2, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range]
      refine sum_mem fun l _ => ?_
      obtain ⟨c, e⟩ := (T.range_characterization_of_embedding _).2 ⟨l, _, _, graded_map_coeff_is_graded r l, one_mul l ▸ trace_power_mul_index T.nu_nonzero_parabolic.2 l, rfl⟩
      have : κ (h.matrix_update_algebra_hom (T.φ c)) ∈ U := u c
      rwa [e, map_div₀, map_div₀, map_pow, map_pow, map_pow, lift_commutes_with_evaluation_algebra_structure, lift_commutes_with_evaluation_algebra_structure, hκ, hκ, div_eq_mul_inv, ← inv_pow] at this) f.2
    rwa [RingHom.comp_apply, g1 j f.1 a, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial] at this
  refine (isAlgebraic_algHom_iff (⟨κ.comp h.iterated_twist.subtype, fun _ => rfl⟩ : h.iterated_twist →ₐ[T.F] K) (κ.comp h.iterated_twist.subtype).injective).1 ?_
  show IsAlgebraic T.F (κ (h.fin_sum_inclusion f / h.fin_sum_inclusion g))
  rw [map_div₀, hκ, hκ, ← mul_div_mul_right _ _ (pow_ne_zero j (inv_ne_zero n)), div_eq_mul_inv]
  exact ((k f a).mul (k g b).inv).isAlgebraic⟩

theorem ext_galois_basis : ∃ D : derivation_basis_derivation_wronskian_galois_invariance T.n h.iterated_twist, ∀ a x, D a (algebraMap T.F h.iterated_twist x) = algebraMap T.F h.iterated_twist (T.d a x) :=
  have := h.is_algebraic_evaluation_algebra_structure
  have := T.φ.charZero
  (exists_nonzero_wronskian_basis m).elim (extend_derivations_algebraic_extension T.d)

attribute [local instance] Polynomial.algebra in
theorem six_zero_instance (f : h.lie_algebra_data) : ∃ (N : ℕ) (g : ℕ → h.lie_algebra_data), (∀ j, h.valuation_structure_valuation_growth_bounds_2 j (g j)) ∧ f = ∑ j ∈ Finset.range N, g j := by
  obtain ⟨γ, -, g2, eta2_over_eta3_cubed⟩ := h.indicator_nnreal_module_map_teichmuller
  have i := Polynomial.isIntegral_iff_isIntegral_coeff.1 (IsIntegral.map_of_comp_eq (T.indicator_nnreal_module_map_teichmuller : T.R →+* Polynomial T.R) γ
    (RingHom.ext fun r => (g2 r).symm) f.2)
  exact ⟨_, fun j => ⟨_, i j⟩, (eta2_over_eta3_cubed f).2.1, Subtype.ext ((eta2_over_eta3_cubed f).2.2.trans (map_sum h.lie_algebra_data.val (fun j => ⟨_, i j⟩) _).symm)⟩

theorem lift_equiv (s : Set h.lie_algebra_data) (i : LinearIndepOn algebraic_closure_Q_in_C id s) : LinearIndepOn ℂ (fun f x => h.evaluation_map_composed x f) s :=
  linearIndependent_iff'.2 fun t c e a b => (Module.forall_dual_apply_eq_zero_iff algebraic_closure_Q_in_C _).1 fun Λ =>
    linearIndependent_iff'.1 i t (fun a => Λ (c a)) (h.closure_implies_universe_membership _ t c Subtype.val (h.inj _ _ fun x => by
      have := congrFun e x
      simp only [map_sum, map_smul, map_zero, Finset.sum_apply, Pi.smul_apply] at this ⊢
      exact this) Λ) a b

theorem up : ∀ A ∈ h.growth_bound_structure, (∀ B, A ≤ B → B ∈ h.growth_bound_structure) ∧ (∀ B ∈ h.growth_bound_structure, A ⊓ B ∈ h.growth_bound_structure) ∧
    ∀ g, A.map (MulAut.conj g).toMonoidHom ∈ h.growth_bound_structure := fun A ⟨B, b, E, l⟩ => by
  classical
  refine ⟨fun _ l' => ⟨B, b, E, l.trans l'⟩, fun A' ⟨B', b', E', l'⟩ => ⟨_, (T.up B b).2.1 B' b', E ∪ E', fun g a =>
    ⟨l ⟨a.1.1, Subgroup.mem_iInf.2 fun f => Subgroup.mem_iInf.1 a.2 ⟨f, Finset.mem_union_left _ f.2⟩⟩,
      l' ⟨a.1.2, Subgroup.mem_iInf.2 fun f => Subgroup.mem_iInf.1 a.2 ⟨f, Finset.mem_union_right _ f.2⟩⟩⟩⟩,
    fun g => ⟨_, (T.up B b).2.2 g, E.image (g • ·), ?_⟩⟩
  rintro _ ⟨⟨a, c, rfl⟩, k⟩
  refine ⟨a, l ⟨c, Subgroup.mem_iInf.2 fun f => ?_⟩, rfl⟩
  have : (g * a * g⁻¹) • g • f.1 = g • f.1 := Subgroup.mem_iInf.1 k ⟨_, Finset.mem_image_of_mem _ f.2⟩
  rwa [mul_smul, inv_smul_smul, mul_smul, smul_left_cancel_iff] at this

def iterated_power_tower_bounded_height_finiteness : structure_equiv_lift where
  X := T.X
  R := h.lie_algebra_data
  ev := h.evaluation_map_composed
  to_onnf_abbrev := h.six_zero_instance
  ind := h.lift_equiv
  Ω := h.saturation_set
  F := h.iterated_twist
  φ := h.iterated_twist.subtype
  range_characterization_of_embedding a := ⟨fun ⟨b, e⟩ => e ▸ b.2, fun k => ⟨⟨a, k⟩, rfl⟩⟩
  G := T.G
  mapped_G_satisfies_condition := T.mapped_G_satisfies_condition
  ρ := MulSemiringAction.toAlgAut T.G algebraic_closure_Q_in_C h.lie_algebra_data
  evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action g f x := (h.ev_smul_eq_mul_valuation_integral_closure_galois g f.1 _).trans (congrArg (h.ev · f.1) (inv_smul_smul g x))
  Op := h.growth_bound_structure
  up := h.up
  cocycle_ray_open f := ⟨_, ⟨m.Γ, m.op.1, {f}, le_rfl⟩, fun g a => Subgroup.mem_iInf.1 a.2 ⟨f, Finset.mem_singleton_self f⟩⟩
  n := T.n
  k := T.k
  kpos := T.kpos
  d := h.ext_galois_basis.choose
  ν := algebraMap T.R _ T.ν
  nu_nonzero_parabolic := ⟨(map_ne_zero_iff _ h.algebra_map_injective_evaluation_algebra_structure).2 T.nu_nonzero_parabolic.1, h.algebra_map_val_eq T.nu_nonzero_parabolic.2⟩
  h := Units.map (algebraMap T.F h.iterated_twist).toMonoidHom T.h

theorem det_discriminant_commutes (t : Fin T.n → T.F) : (of fun a b => h.ext_galois_basis.choose a (algebraMap T.F h.iterated_twist (t b))).det =
    algebraMap T.F h.iterated_twist (of fun a b => T.d a (t b)).det :=
  (congrArg det (Matrix.ext fun a b => h.ext_galois_basis.choose_spec a (t b))).trans ((algebraMap T.F h.iterated_twist).map_det _).symm

theorem compatibility_evaluation_algebra_structure (t : Fin T.n → T.F) (t' : Fin T.n → h.iterated_twist) (e : ∀ b, (t' b).1 = h.matrix_update_algebra_hom (T.φ (t b))) : h.iterated_power_tower_bounded_height_finiteness.atom_2 t' = h.matrix_update_algebra_hom (T.atom_2 t) := by
  obtain rfl : t' = fun b => algebraMap T.F h.iterated_twist (t b) := funext fun b => Subtype.ext (e b)
  show h.fin_sum_inclusion (algebraMap T.R _ T.ν) * (algebraMap T.F h.iterated_twist T.h * (of fun a b => h.ext_galois_basis.choose a (algebraMap T.F h.iterated_twist (t b))).det ^ T.k).1 = _
  rw [det_discriminant_commutes, ← map_pow, ← map_mul (algebraMap T.F h.iterated_twist), atom_2, map_mul h.matrix_update_algebra_hom, lift_commutes_with_evaluation_algebra_structure]
  rfl

theorem group_action_compat_algebraMap (g : T.G) (f : T.R) : g • algebraMap T.R h.lie_algebra_data f = algebraMap T.R h.lie_algebra_data (T.ρ g f) :=
  Subtype.ext (h.smul_algebraMap_eq_algebraMap_rho g f)

theorem lift_factorization_existence (c : T.galois_invariance_graded_algebra_evaluation_complex) : h.iterated_power_tower_bounded_height_finiteness.galois_invariance_graded_algebra_evaluation_complex := by
  obtain ⟨t, n⟩ := exists_nonzero_wronskian_basis m
  refine main_property_from_wronskian_and_equivariance h.iterated_power_tower_bounded_height_finiteness (fun b => algebraMap T.F h.iterated_twist (t b)) ((h.det_discriminant_commutes t).trans_ne ((map_ne_zero _).2 n)) fun g t' e => ?_
  have k : ∀ a, h.iterated_power_tower_bounded_height_finiteness.ext (h.iterated_power_tower_bounded_height_finiteness.ρ g).toRingEquiv (h.matrix_update_algebra_hom a) = h.matrix_update_algebra_hom (T.ext (T.ρ g).toRingEquiv a) :=
    RingHom.congr_fun (f := (h.iterated_power_tower_bounded_height_finiteness.ext (h.iterated_power_tower_bounded_height_finiteness.ρ g).toRingEquiv).toRingHom.comp h.matrix_update_algebra_hom)
      (g := h.matrix_update_algebra_hom.comp (T.ext (T.ρ g).toRingEquiv).toRingHom) (IsFractionRing.ringHom_ext (A := T.R) fun f =>
        ((congrArg _ (h.lift_commutes_with_evaluation_algebra_structure f)).trans ((ext_iota_commutes (T := h.iterated_power_tower_bounded_height_finiteness) _ _).trans (congrArg h.fin_sum_inclusion (h.group_action_compat_algebraMap g f)))).trans
          ((congrArg h.matrix_update_algebra_hom (ext_iota_commutes _ f)).trans (h.lift_commutes_with_evaluation_algebra_structure _)).symm)
  obtain ⟨π, p⟩ := galois_prime_element_existence T g
  exact (h.compatibility_evaluation_algebra_structure (fun b => π (t b)) t' fun b => (e b).trans ((k _).trans (congrArg h.matrix_update_algebra_hom (p _).symm))).trans
    ((congrArg h.matrix_update_algebra_hom ((c g).2.2 t _ fun b => p _)).trans ((congrArg _ (h.compatibility_evaluation_algebra_structure t _ fun _ => rfl)).trans (k _)).symm)

abbrev r : T.R →ₐ[algebraic_closure_Q_in_C] h.lie_algebra_data := IsScalarTower.toAlgHom algebraic_closure_Q_in_C T.R h.lie_algebra_data

theorem derivative_injectivity (x : T.X) (t₀ : T.R) (t : Fin T.n → T.R) (k : ∃! τ, T.power_series_expansion_field_extension_approximation x t₀ t τ) :
    ∃! τ, h.iterated_power_tower_bounded_height_finiteness.power_series_expansion_field_extension_approximation x (h.r t₀) (fun b => h.r (t b)) τ := by
  obtain ⟨τ, ⟨a, b, c⟩, u⟩ := k
  let _ := τ.toRingHom.toAlgebra
  have : FaithfulSMul T.R h.lie_algebra_data := (faithfulSMul_iff_algebraMap_injective ..).2 h.algebra_map_injective_evaluation_algebra_structure
  obtain ⟨ψ, p, q⟩ := hensel_lift_unique_global (σ := Fin T.n) (fun f => (a f).trans (h.eval_rename_row_scaling f x).symm) (h.unit_avoidance_subset x)
  refine ⟨⟨ψ.toRingHom, fun s => (ψ.commutes (algebraMap algebraic_closure_Q_in_C T.R s)).symm.symm.trans (τ.commutes s) ▸ congrArg ψ (h.r.commutes s).symm⟩,
    ⟨p, (ψ.commutes _).trans (b.trans (congrArg _ (h.eval_rename_row_scaling _ x).symm)), fun l => (ψ.commutes _).trans
      ((c l).trans (congrArg (MvPowerSeries.C · + _) (h.eval_rename_row_scaling _ x).symm))⟩, fun χ ⟨a', b', c'⟩ => AlgHom.ext fun f => ?_⟩
  exact AlgHom.congr_fun (q ⟨χ.toRingHom, AlgHom.congr_fun (u (χ.comp h.r) ⟨fun f => (a' _).trans (h.eval_rename_row_scaling f x),
    b'.trans (congrArg _ (h.eval_rename_row_scaling _ x)), fun l => (c' l).trans (congrArg (MvPowerSeries.C · + _) (h.eval_rename_row_scaling _ x))⟩)⟩ a') f

theorem mem_iff_evaluation_algebra_structure {A : Subgroup T.G} {f : T.R} : h.r f ∈ h.iterated_power_tower_bounded_height_finiteness.span_implies A ↔ f ∈ T.span_implies A :=
  forall₂_congr fun g _ => (Eq.congr_left (h.group_action_compat_algebraMap g f)).trans h.algebra_map_injective_evaluation_algebra_structure.eq_iff

def product_height : h.iterated_power_tower_bounded_height_finiteness.main_structure_graded_algebra_evaluation_complex where
  κ := m.κ
  z i := h.r (m.z i)
  integer_matrix_one i := h.algebra_map_val_eq (m.integer_matrix_one i)
  Γ := m.Γ
  op := ⟨⟨_, m.op.1, ∅, inf_le_left⟩, fun _ => h.property_R_monotone_with_params⟩
  full f := by
    have e : Algebra.adjoin algebraic_closure_Q_in_C (Set.range fun i => h.r (m.z i)) = (Algebra.adjoin algebraic_closure_Q_in_C (Set.range m.z)).map h.r := by
      rw [AlgHom.map_adjoin, ← Set.range_comp]; rfl
    exact ⟨fun k => (h.invariant_element_in_range fun g => k g.1 g.2).elim fun a t => e.ge ⟨a, (m.full a).1 (h.mem_iff_evaluation_algebra_structure.1
      (t.symm.subst (motive := (· ∈ h.iterated_power_tower_bounded_height_finiteness.span_implies m.Γ)) k)), t⟩, fun k => (e.le k).elim fun a t =>
        t.2.subst (motive := (· ∈ h.iterated_power_tower_bounded_height_finiteness.span_implies m.Γ)) (h.mem_iff_evaluation_algebra_structure.2 ((m.full a).2 t.1))⟩
  free := m.free
  sep A o l x x' k := by
    obtain ⟨g, a, rfl⟩ := m.sep _ m.op.1 le_rfl x x' fun f c =>
      (h.eval_rename_row_scaling f x').symm.trans ((k _ (h.mem_iff_evaluation_algebra_structure.2 fun g b => c g (l b))).trans (h.eval_rename_row_scaling f x))
    exact ⟨g, h.inst_mem_setOf o l a x k, rfl⟩
  e := m.e
  χ := m.χ
  degree_eq_e := m.degree_eq_e
  special_mu_set w := (exists_congr fun x => Eq.congr_right (funext fun i => h.eval_rename_row_scaling _ x)).trans ((m.special_mu_set w).trans (and_congr_right'
    (forall_congr' fun P => imp_congr_left ((map_eq_zero_iff h.r h.algebra_map_injective_evaluation_algebra_structure).symm.trans
      (Eq.congr_left (MvPolynomial.comp_aeval_apply _ _ _))))))
  J I := h.r (m.J I)
  jac I t' e := by
    obtain ⟨t, k⟩ := restrict_upper (m := m) I
    have := congrArg h.matrix_update_algebra_hom (m.jac I t k)
    rw [map_mul, map_pow, lift_commutes_with_evaluation_algebra_structure, lift_commutes_with_evaluation_algebra_structure, ← h.compatibility_evaluation_algebra_structure t t' fun b => (e b).trans (by rw [k, map_div₀, lift_commutes_with_evaluation_algebra_structure, lift_commutes_with_evaluation_algebra_structure]; rfl)] at this
    exact this
  congruence_vanishing_with_moment_data I := h.mem_iff_evaluation_algebra_structure.2 (m.congruence_vanishing_with_moment_data I)
  derivative_injectivity x := (m.derivative_injectivity x).imp fun I k => ⟨((congrArg (h.evaluation_map_composed x) (map_mul h.r _ _).symm).trans (h.eval_rename_row_scaling _ x)).trans_ne k.1, h.derivative_injectivity x _ _ k.2⟩
def ext : Ext m h.product_height where
  x := .refl _
  g := .refl _
  r := h.r
  κ := .refl _
  n := rfl
  act y := ⟨fun _ => rfl, fun _ => rfl, (h.eval_rename_row_scaling · y)⟩
  product_height := ⟨fun _ => rfl, fun _ => Iff.rfl, fun c => (congrArg (· ∈ m.χ) Finsupp.mapDomain_id).symm.to_iff, fun _ => rfl⟩

end evaluation_structure_derivation_wronskian_galois_invariance
end almost_complex_lattice_automorphic.valuation_frobenius_approximation.dc_condition
