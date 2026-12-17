import Proofs.galois_action_dual_pair

set_option autoImplicit false
noncomputable section
namespace complex_torus_lattice.P.over_morphism_galois_invariance
open abelian_variety_computability CategoryTheory AlgebraicGeometry MonObj Matrix Multiplicative
open matrix_quadratic_form_bounds (fin_g_coproduct)
open matrix_quadratic_form_bounds.matrix_bound_from_data (field_structure_def)

theorem mod_reduction_mul {I : Type} [Fintype I] [DecidableEq I] (n : ℕ+) (a b : Matrix I I modular_family_torsion) :
    decode_index n (a * b) = decode_index n a * decode_index n b :=
  Matrix.map_mul (f := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp modular_family_torsion.subtype)

variable {K : intermediate_field_Q_abelian_variety_classification}

theorem lift_mv_poly (e : algebraic_closure_Q_abelian_variety_classification →+* ℂ) {k : field_structure_def} (r : lie_algebra_slice_axioms_bundle k →* stabilizer_of_intermediate_field K) (c : lie_algebra_slice_axioms_bundle k →* lie_algebra_slice_axioms_bundle k) (hr : approximation_data_structure_inner_product_convergence e r)
    (hc : star_compatible_homomorphism c) (s : lie_algebra_slice_axioms_bundle k) (x : algebraic_closure_Q_abelian_variety_classification) (hx : is_algebraic_conjugate x) : r (c s) x = r s x := by
  obtain ⟨y, hy⟩ := hx
  have h : e (r s y) = starRingEnd ℂ (e (r s x)) := hy (e.comp (r s : algebraic_closure_Q_abelian_variety_classification →+* algebraic_closure_Q_abelian_variety_classification))
  apply e.injective
  calc e (r (c s) x) = (c s).1 (e x) := hr _ _
    _ = starRingEnd ℂ (s.1 (starRingEnd ℂ (e x))) := hc _ _
    _ = starRingEnd ℂ (e (r s y)) := by rw [← hy e, hr]
    _ = e (r s x) := by rw [h, Complex.conj_conj]

theorem to_int_finsupp {A : proper_integral_group_scheme K} {g : ℕ} (Φ : dual_basis_structure_galois_valuation_descent A g) (e : algebraic_closure_Q_abelian_variety_classification →+* ℂ) {k : field_structure_def} (r : lie_algebra_slice_axioms_bundle k →* stabilizer_of_intermediate_field K)
    (c : lie_algebra_slice_axioms_bundle k →* lie_algebra_slice_axioms_bundle k) (hr : approximation_data_structure_inner_product_convergence e r) (hc : star_compatible_homomorphism c) (n : ℕ+) (p : fin_g_coproduct g → ZMod n)
    (hP : ∀ s : stabilizer_of_intermediate_field K, (∀ x, is_algebraic_conjugate x → s x = x) → H_det_one s (Φ.t n (ofAdd p)) = Φ.t n (ofAdd p)) (s : lie_algebra_slice_axioms_bundle k) :
    decode_index n ((Φ.L.reindex_T r).ρ (c s)) *ᵥ p = decode_index n ((Φ.L.reindex_T r).ρ s) *ᵥ p := by
  have hu : ∀ x, is_algebraic_conjugate x → ((r s)⁻¹ * r (c s)) x = x := fun x hx => by
    rw [AlgEquiv.mul_apply, lift_mv_poly e r c hr hc s x hx, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
  have h1 : decode_index n (Φ.L.ρ ((r s)⁻¹ * r (c s))) *ᵥ p = p := by
    have h := hP _ hu
    rw [Φ.law] at h
    exact ofAdd.injective ((Φ.unit_product_from_list n).1 h)
  show decode_index n (Φ.L.ρ (r (c s))) *ᵥ p = decode_index n (Φ.L.ρ (r s)) *ᵥ p
  conv_lhs => rw [← mul_inv_cancel_left (r s) (r (c s))]
  rw [map_mul, mod_reduction_mul, ← Matrix.mulVec_mulVec, h1]

def probability_x (K : intermediate_field_Q_abelian_variety_classification) : Over.mk (spec_map_of_ring_hom_abelian_variety_classification (algebraMap K algebraic_closure_Q_abelian_variety_classification)) ⟶ Over.mk (spec_map_of_ring_hom_abelian_variety_classification (RingHom.id K)) :=
  Over.homMk (spec_map_of_ring_hom_abelian_variety_classification (algebraMap K algebraic_closure_Q_abelian_variety_classification)) (by simp [spec_map_of_ring_hom_abelian_variety_classification])

theorem post_composition_with_over_morphism_injective {A : proper_integral_group_scheme K} : Function.Injective fun P : A.pointed_stalk_hom (RingHom.id K) => probability_x K ≫ P := by
  intro P Q h
  haveI : Epi (spec_map_of_ring_hom_abelian_variety_classification (algebraMap K algebraic_closure_Q_abelian_variety_classification)) := Flat.epi_of_flat_of_surjective _
  have h' : spec_map_of_ring_hom_abelian_variety_classification (algebraMap K algebraic_closure_Q_abelian_variety_classification) ≫ P.left = spec_map_of_ring_hom_abelian_variety_classification (algebraMap K algebraic_closure_Q_abelian_variety_classification) ≫ Q.left :=
    congrArg CommaMorphism.left h
  exact Over.OverMorphism.ext ((cancel_epi _).1 h')

theorem galois_action_fixes_composed_over_morphism {A : proper_integral_group_scheme K} (s : stabilizer_of_intermediate_field K) (P : A.pointed_stalk_hom (RingHom.id K)) : H_det_one s (probability_x K ≫ P) = probability_x K ≫ P := by
  unfold H_det_one
  rw [← Category.assoc]
  congr 1
  ext
  simp only [Over.comp_left, Over.homMk_left, probability_x, spec_map_of_ring_hom_abelian_variety_classification, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext s.commutes)

theorem finite_order_preserved_under_over_composition {A : proper_integral_group_scheme K} (P : A.pointed_stalk_hom (RingHom.id K)) (h : IsOfFinOrder P) :
    IsOfFinOrder (probability_x K ≫ P) := by
  obtain ⟨n, hn, h_find_spec_5⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, by rw [← MonObj.comp_pow, h_find_spec_5, MonObj.comp_one]⟩

end complex_torus_lattice.P.over_morphism_galois_invariance

open abelian_variety_computability CategoryTheory AlgebraicGeometry MonObj Matrix Multiplicative in
theorem complex_torus_lattice.P.namespace_main_result : complex_torus_lattice.embedding_dual_bound := by
  unfold complex_torus_lattice.embedding_dual_bound complex_torus_lattice.tree_node_tree_pullback_submodule
  intro K _ A _ e g Φ k r c X Y hr hc hXY ht
  obtain ⟨m, hm⟩ : ∃ m : ℕ+, (m : ℕ) = X.factorial := ⟨⟨X.factorial, Nat.factorial_pos X⟩, rfl⟩
  obtain ⟨N, valuation_bound_submodule, hNX, hN⟩ := ht m
  have key : ∀ P : complex_torus_lattice.main_structure_unitary_approximation_setup A, (∀ s : complex_torus_lattice.stabilizer_of_intermediate_field K, (∀ x, complex_torus_lattice.is_algebraic_conjugate x → s x = x) → complex_torus_lattice.H_det_one s P = P) → ∀ n : ℕ+,
      P ^ (n : ℕ) = 1 → ∃ p, Φ.t n (ofAdd p) = P ∧
        ∀ s, complex_torus_lattice.decode_index n ((Φ.L.reindex_T r).ρ (c s)) *ᵥ p = complex_torus_lattice.decode_index n ((Φ.L.reindex_T r).ρ s) *ᵥ p := by
    intro P hfix n hn
    obtain ⟨p, hp⟩ := MonoidHom.mem_range.1 (((Φ.unit_product_from_list n).2 P).2 hn)
    have hp' : Φ.t n (ofAdd (toAdd p)) = P := by simpa using hp
    exact ⟨toAdd p, hp', complex_torus_lattice.P.over_morphism_galois_invariance.to_int_finsupp Φ e r c hr hc n _ (fun s hs => by rw [hp']; exact hfix s hs)⟩
  have hS : {P : complex_torus_lattice.main_structure_unitary_approximation_setup A | IsOfFinOrder P ∧ ∀ s : complex_torus_lattice.stabilizer_of_intermediate_field K, (∀ x, complex_torus_lattice.is_algebraic_conjugate x → s x = x) → complex_torus_lattice.H_det_one s P = P} ⊆
      (fun p => Φ.t m (ofAdd p)) ''
        ↑(Fintype.piFinset fun _ : matrix_quadratic_form_bounds.fin_g_coproduct g => Finset.univ.filter fun x : ZMod m => N • x = 0) := by
    rintro P ⟨hf, hfix⟩
    obtain ⟨n0, quadratic_form_real_part_nonnegativity⟩ : ∃ n0 : ℕ+, (n0 : ℕ) = orderOf P := ⟨⟨orderOf P, hf.orderOf_pos⟩, rfl⟩
    obtain ⟨p0, hp0, cons_le_sum_pairs⟩ := key P hfix n0 (by rw [quadratic_form_real_part_nonnegativity]; exact pow_orderOf_eq_one P)
    obtain ⟨theta_nonvanishing_bound, h_val_bound_12, h_valuation_sub, h0⟩ := ht n0
    have hP0 : P ^ theta_nonvanishing_bound = 1 := by rw [← hp0, ← map_pow, ← ofAdd_nsmul, h0 p0 cons_le_sum_pairs, ofAdd_zero, map_one]
    obtain ⟨j, hj⟩ := Nat.dvd_factorial h_val_bound_12 h_valuation_sub
    obtain ⟨p, hp, ratio_le_sum_cross⟩ := key P hfix m (by rw [hm, hj, pow_mul, hP0, one_pow])
    refine ⟨p, Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩), hp⟩
    have := congrFun (hN p ratio_le_sum_cross) i
    simpa using this
  have norm_inv_two_complex_le_one : ((Fintype.piFinset fun _ : matrix_quadratic_form_bounds.fin_g_coproduct g => Finset.univ.filter fun x : ZMod m => N • x = 0).card : ℕ∞) ≤ Y := by
    have : (Fintype.piFinset fun _ : matrix_quadratic_form_bounds.fin_g_coproduct g => Finset.univ.filter fun x : ZMod m => N • x = 0).card ≤
        N ^ Fintype.card (matrix_quadratic_form_bounds.fin_g_coproduct g) := by
      rw [Fintype.card_piFinset, ← Finset.card_univ]
      refine Finset.prod_le_pow_card _ _ _ fun _ _ => ?_
      convert IsAddCyclic.card_nsmul_eq_zero_le (α := ZMod m) valuation_bound_submodule using 2
    exact_mod_cast this.trans ((Nat.pow_le_pow_left hNX _).trans hXY)
  have h1 : {P : complex_torus_lattice.main_structure_unitary_approximation_setup A | IsOfFinOrder P ∧ ∀ s : complex_torus_lattice.stabilizer_of_intermediate_field K, (∀ x, complex_torus_lattice.is_algebraic_conjugate x → s x = x) → complex_torus_lattice.H_det_one s P = P}.encard
      ≤ Y :=
    (Set.encard_le_encard hS).trans ((Set.encard_image_le _ _).trans (by rw [Set.encard_coe_eq_coe_finsetCard]; exact norm_inv_two_complex_le_one))
  refine ⟨h1, le_trans ?_ h1⟩
  have hinj : Set.InjOn (fun P : A.pointed_stalk_hom (RingHom.id K) => complex_torus_lattice.P.over_morphism_galois_invariance.probability_x K ≫ P) {P | IsOfFinOrder P} :=
    fun _ _ _ _ h => complex_torus_lattice.P.over_morphism_galois_invariance.post_composition_with_over_morphism_injective h
  rw [← hinj.encard_image]
  refine Set.encard_le_encard ?_
  rintro _ ⟨P, hP, rfl⟩
  exact ⟨complex_torus_lattice.P.over_morphism_galois_invariance.finite_order_preserved_under_over_composition P hP, fun s _ => complex_torus_lattice.P.over_morphism_galois_invariance.galois_action_fixes_composed_over_morphism s P⟩
