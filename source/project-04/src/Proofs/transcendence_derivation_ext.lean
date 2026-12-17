import Proofs.derivation_filtration
import Proofs.algebraic_independence_span

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.filtered_submodule_leading_term_transcendence
open IntermediateField GT reduction_valuation_roth transcendence_bounded_freeness.dual_pair_separation.J Submodule Set Module derivation_approximation_framework.graph_ring_hom_valuation
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
theorem mem_val_image_iff_exists_pair {L S : Type} [Field L] [Field S] {O : ValuationSubring L} {φ : O →+* S} {G : Set L} {b : S} : b ∈ project_2 φ G ↔ ∃ g ∈ G, (g, b) ∈ A_is_normal φ :=
  ⟨fun ⟨g, m, e⟩ => ⟨g.1, m, projection_in_sort.2 ⟨g.2, e⟩⟩, fun ⟨g, m, e⟩ => (projection_in_sort.1 e).elim fun h e => ⟨⟨g, h⟩, m, e⟩⟩

theorem main_extension_construction (lifted_char_poly_eval : implies_full_data) (valuation_extension_property_instance : valuation_extension_property_derivation_approximation_framework) (sigma_tendsto_at_top : height_reduction_statement) (valuation_ring_derivation_main_theorem : span_commutes_with_embedding) (main_result_assembly_valuation_subring_algebra_extension_invariance : limit_system_def) (psi : filtration_from_valuation_bound) (main_conjecture_implies_lifting_approximation : lifting_and_approximation_property) {k F K σ β κ : Type} [Field k] [CharZero k] [Field F] [Field K] [Algebra k F]
    [Algebra F K] [Algebra k K] [IsScalarTower k F K] [Algebra dual_algebraic_closure_Q k] [Algebra dual_algebraic_closure_Q F] [IsScalarTower dual_algebraic_closure_Q k F] (monotone_in_g_independence_valuation : field_extension_finitely_generated dual_algebraic_closure_Q k) (ge : algebraic_elements_in_bottom k K) [Fintype σ] [DecidableEq σ]
    {z : σ → K} {D : σ → Derivation k K K} (f : tangent_space_structure z D) {n N : ℕ} (bounded_function_finset : Box k F (cubic_rational_function_identity D n : Set K) N) [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ] {s : β → F} {y : κ → K}
    (main_composite_result_from_isomorphism : IsTranscendenceBasis dual_algebraic_closure_Q s) (ty : IsTranscendenceBasis F y) :
    ∃ (S τ : Type) (_ : Field S) (_ : Fintype τ) (_ : DecidableEq τ) (_ : Algebra K S) (_ : Algebra F S) (_ : Algebra dual_algebraic_closure_Q S) (_ : IsScalarTower F K S) (_ : IsScalarTower dual_algebraic_closure_Q F S)
      (ξ : τ → S) (Δ : β ⊕ τ ⊕ κ → Derivation dual_algebraic_closure_Q S S) (a : K), tangent_space_structure (Sum.elim (algebraMap F S ∘ s) (Sum.elim ξ (algebraMap K S ∘ y))) Δ ∧ a ≠ 0 ∧ ∀ M (x : Fin M → K),
      ∃ Ψ : ℕ → ℕ → Submodule F S, Ab (algebraMap F S ∘ s) Δ (algebraMap K S ∘ x) Ψ ∧ sl2_triple_quadratic_forms (Ψ n 0) (algebraMap K S a) ξ N ∧
        (IsEmpty κ → ∀ w, 1 ∈ Ψ w 0 → (∀ i, ξ i ∈ Ψ w 0) → growth_parameters k K w) ∧
        (transcendence_basis_derivation_property k K → ∃ m, ∀ w c, ∃ θ ≠ 0, ∀ g, algebraMap K S g ∈ Ψ w c → θ * g ∈ span F (cubic_rational_function_identity D (w + c * m) : Set K)) := by
  obtain ⟨Ω, L, S, τ, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, O, φ, t, z', ξ, index_map_x, j, a, fr, poly_size_bound, hξ, finite_index_sup_implies_fg, tt, transcendence_basis_valuation_lt_one, un, value_group_s, lo, hc, hs, hx, hj, hF, independent_2, hV, a0, hγ⟩ :=
    main_conjecture_implies_lifting_approximation k F K monotone_in_g_independence_valuation f.fg ge _ N bounded_function_finset β κ s y main_composite_result_from_isomorphism ty
  have := char_zero_extension k Ω
  have transcendence_basis_3 : IsTranscendenceBasis Ω (Sum.elim ξ (j ∘ y)) := transcendence_basis_extraction transcendence_basis_valuation_lt_one.1 tt.isAlgebraic_field (by
    rintro _ ⟨i | i, rfl⟩
    exacts [Subalgebra.algebraMap_mem _ _, Algebra.subset_adjoin ⟨i, rfl⟩]) (by rw [Fintype.card_sum (α := Option β), add_comm])
  obtain ⟨bounded_valuation_property_valuation_bounds_4, fL, -⟩ := (lifted_char_poly_eval Ω L (field_extension_finitely_generated.top Ω finite_index_sup_implies_fg) _ _ transcendence_basis_3).1
  obtain ⟨D', f', -⟩ := (lifted_char_poly_eval k K f.fg _ _ (transcendence_basis_glue poly_size_bound ty)).1
  obtain ⟨c, c0, hc0⟩ := (main_result_assembly_valuation_subring_algebra_extension_invariance k K f.fg σ z D f 0).2.2.1 _ _ D' f'
  have R := rel valuation_ring_derivation_main_theorem ge fr f' fL (by
    rintro (i | i)
    exacts [hξ i, ⟨1, one_ne_zero, 0, by simp⟩])
  have hY : ∀ i, ∃ h, φ ⟨Sum.elim ξ (j ∘ y) i, h⟩ = Sum.elim index_map_x (algebraMap K S ∘ y) i := by
    rintro (i | i)
    exacts [hx i, hj _]
  obtain ⟨adjoin_finset_is_finitely_generated, h_adjugate_property⟩ := transcendence_basis_preservation valuation_extension_property_instance finite_index_sup_implies_fg transcendence_basis_valuation_lt_one value_group_s lo hc (s := algebraMap F S ∘ s) hs hY
  obtain ⟨Δ, lifted_char_poly_result, -⟩ := (lifted_char_poly_eval dual_algebraic_closure_Q S adjoin_finset_is_finitely_generated _ _ h_adjugate_property).1
  refine ⟨S, τ, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, index_map_x, Δ, c ^ n * a, lifted_char_poly_result, mul_ne_zero (pow_ne_zero _ c0) a0, fun M x => ?_⟩
  obtain ⟨Ψ, index_map_fin2_to_fin7, hΨ⟩ := psi Ω L S β (τ ⊕ κ) O φ t _ bounded_valuation_property_valuation_bounds_4 (algebraMap F S ∘ s) _ Δ finite_index_sup_implies_fg tt fL transcendence_basis_valuation_lt_one un value_group_s lo hc hs hY lifted_char_poly_result F (Fin M) (fun i => ⟨j (x i), (hj (x i)).1⟩) hF.le
  have ex : (φ ∘ fun i => (⟨j (x i), (hj (x i)).1⟩ : O)) = algebraMap K S ∘ x := funext fun i => (hj (x i)).2
  rw [ex] at index_map_fin2_to_fin7
  have psi_iff_exists_g : ∀ w c b, b ∈ Ψ w c ↔ ∃ g, full_diophantine_data bounded_valuation_property_valuation_bounds_4 w (fun O' => ht (j ∘ x) O' ^ c) g ∧ (g, b) ∈ A_is_normal φ := fun w c b => by
    rw [← SetLike.mem_coe, hΨ, mem_val_image_iff_exists_pair]
    rfl
  have m0 : ∀ w b, b ∈ Ψ w 0 ↔ ∃ g ∈ span Ω (j '' cubic_rational_function_identity D' w), (g, b) ∈ A_is_normal φ := fun w b => by
    simp only [psi_iff_exists_g, pow_zero, ← R, eq_unit]
  have gj : ∀ g, (j g, algebraMap K S g) ∈ A_is_normal φ := fun g => projection_in_sort.2 (hj g)
  refine ⟨Ψ, index_map_fin2_to_fin7, ⟨(map_ne_zero _).2 (mul_ne_zero (pow_ne_zero _ c0) a0), fun γ l => ?_⟩, fun _ w h1 h2 => ?_, fun gt => ?_⟩
  · obtain ⟨G, m, e⟩ := mem_val_image_iff_exists_pair.1 (hγ γ l)
    refine (m0 _ _).2 ⟨j (c ^ n) * G, scalar_mul_span_in_submodule _ ?_ m, ?_⟩
    · rintro _ ⟨g, p, rfl⟩
      exact subset_span ⟨_, (hc0 n g).1 p, map_mul _ _ _⟩
    · rw [map_mul, mul_assoc]
      exact mul_mem (gj (c ^ n)) e
  · obtain ⟨G, m, e⟩ := (m0 _ _).1 h1
    choose G' m' e' using fun i => (m0 _ _).1 (h2 i)
    have ne : cubic_rational_function_identity D' w ≠ ⊥ := fun q => by
      have : G = 0 := by simpa [q] using m
      exact one_ne_zero (graph_zero_first_implies_zero_second (this ▸ e))
    refine (main_result_assembly_valuation_subring_algebra_extension_invariance k K f.fg _ _ D' f' w).2.2.2.1.2 ⟨ne, algebraic_extension_from_transcendence j _ f'.tb (up (φ := φ) (E := K) (fun c b h => ?_) (r' := index_map_x) (fun i => ?_) independent_2) (fun i => ratio_def j ne (m' i) m) (by simp)⟩
    · obtain ⟨d, rfl⟩ := hF.ge (mem_val_image_iff_exists_pair.2 ⟨_, ⟨c, rfl⟩, h⟩)
      exact ⟨_, (IsScalarTower.algebraMap_apply F K S d).symm⟩
    · simpa using mul_mem (e' i) (graph_inverse_membership e one_ne_zero)
  · obtain ⟨m, -, g, degree_bound_s, hg⟩ := (sigma_tendsto_at_top k K f.fg _ _ D' f' _ x).1 gt
    have hg' : full_diophantine_data bounded_valuation_property_valuation_bounds_4 m (fun O => (ht (j ∘ x) O)⁻¹) (j g) := valuation_log_sup.2 fun o => by
      rw [R]
      refine subset_span ⟨_, valuation_log_sup.1 hg o, ?_⟩
      cases o <;> simp
    refine ⟨m, fun w c' => ⟨(c ^ (w + c' * m))⁻¹ * g ^ c', mul_ne_zero (inv_ne_zero (pow_ne_zero _ c0)) (pow_ne_zero _ degree_bound_s), fun u p => ?_⟩⟩
    obtain ⟨G, q, e⟩ := (psi_iff_exists_g _ _ _).1 p
    have r := power_product_in hg' q
    rw [R] at r
    have e' : (j g ^ c' * G, algebraMap K S (g ^ c' * u)) ∈ A_is_normal φ := by
      rw [map_mul, ← map_pow]
      exact mul_mem (gj (g ^ c')) e
    rw [mul_assoc]
    refine scalar_mul_span_in_submodule _ (fun v p => subset_span ((hc0 _ _).2 ?_)) (reduction_map_lift_addMonoidHom independent_2 (hV _ (mem_val_image_iff_exists_pair.2 ⟨_, r, e'⟩)))
    rwa [mul_inv_cancel_left₀ (pow_ne_zero _ c0)]

theorem alias_main_conjunction_first_group : derivation_approximation_framework.main_conjunction_first_group := by
  intro lifted_char_poly_eval valuation_extension_property_instance _ sigma_tendsto_at_top _ valuation_ring_derivation_main_theorem main_result_assembly_valuation_subring_algebra_extension_invariance psi key_ideal_membership_step_main conditional_generating_tuple_existence key_ideal_membership_step_implies_submodule_membership main_conjecture_implies_lifting_approximation k F K _ _ _ _ _ _ _ _ _ _ _ monotone_in_g_independence_valuation fg ge σ _ _ z D lam W f trivial_type_class bounded_function_finset
  classical
  have := char_zero_extension k F
  have main_upper_bound_expression : field_extension_finitely_generated k F := by
    obtain ⟨_, _, _, _, _, _, _, _, T, -⟩ := bounded_function_finset
    exact T.fg
  obtain ⟨β, _, s, main_composite_result_from_isomorphism⟩ := nonvanishing_rank_stop.transcendence_basis_exists_field_embedding_algebraic_transfer (monotone_in_g_independence_valuation.trans main_upper_bound_expression)
  have := Fintype.ofFinite β
  refine ⟨fun value_group_s => ?_, fun gt m m0 d lv specialized_dimension => ?_⟩
  · let y : Empty → K := Empty.elim
    have : Algebra.IsAlgebraic (Algebra.adjoin F (range y)) K := ⟨fun a => by
      obtain ⟨c, rfl⟩ := value_group_s a
      exact isAlgebraic_algebraMap (algebraMap F (Algebra.adjoin F (range y)) c)⟩
    have ty : IsTranscendenceBasis F y := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite F y (by simp)
    obtain ⟨dyadic_divisibility, successor_x, -⟩ := (lifted_char_poly_eval F K (field_extension_finitely_generated.top F fg) _ _ ty).1
    obtain ⟨S, τ, _, _, _, _, _, _, _, _, ξ, Δ, a, lifted_char_poly_result, a0, H⟩ := main_extension_construction lifted_char_poly_eval valuation_extension_property_instance sigma_tendsto_at_top valuation_ring_derivation_main_theorem main_result_assembly_valuation_subring_algebra_extension_invariance psi main_conjecture_implies_lifting_approximation monotone_in_g_independence_valuation ge f bounded_function_finset main_composite_result_from_isomorphism ty
    obtain ⟨Ψ, index_map_fin2_to_fin7, main_bounded_result, H, -⟩ := H 2 ![1, a]
    have sc : ∀ (u : K) w b, b ∈ Ψ w 0 → algebraMap K S u * b ∈ Ψ w 0 := fun u w b p => by
      obtain ⟨c, rfl⟩ := value_group_s u
      rw [← IsScalarTower.algebraMap_apply, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ p
    have sc' : ∀ (u : K) w b, algebraMap K S u * b ∈ Ψ w 0 → u ≠ 0 → b ∈ Ψ w 0 := fun u w b p n => by
      have := sc u⁻¹ _ _ p
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ n, map_one, one_mul] at this
    have aeval_ring_hom_transcendence_composite_result : wronskian_det_derivation_valuation_bounds_6 dyadic_divisibility y = 1 := Matrix.det_isEmpty
    have st := key_ideal_membership_step_main F K S β τ Empty s ξ y dyadic_divisibility Δ main_composite_result_from_isomorphism successor_x lifted_char_poly_result 2 ![1, a] Ψ a 1 1 (fun _ => a) y (fun _ => 1) lam W 1 0 0 0 index_map_fin2_to_fin7 (by
        rintro _ (rfl | ⟨i, -⟩)
        exacts [⟨0, rfl⟩, i.elim]) (top_le_iff.1 fun u _ => (value_group_s u).elim fun c e => e ▸ IntermediateField.algebraMap_mem _ c)
      ⟨⟨one_ne_zero, fun _ => a0⟩, ⟨⟨0, rfl⟩, fun _ => ⟨1, by simp⟩⟩, ⟨by simp, fun i => i.elim⟩⟩ (aeval_ring_hom_transcendence_composite_result.trans_ne one_ne_zero) trivial_type_class main_bounded_result
      (fun v _ => by simpa using sc v _ _ index_map_fin2_to_fin7.one.1)
    have st' : ∀ γ : τ → ℕ, (∀ i, γ i ≤ 1) → ∏ i, ξ i ^ γ i ∈ Ψ (lam + 1) 0 := fun γ l => by
      have := sc' _ _ _ (st γ l 1 (by simp)) (by simp [log_cubed_bound, aeval_ring_hom_transcendence_composite_result, a0, zpow_ne_zero])
      rwa [zero_add] at this
    refine H inferInstance _ (by simpa using st' 0 fun _ => Nat.zero_le _) fun i => ?_
    have := st' (Pi.single i 1) fun j => by rw [Pi.single_apply]; split_ifs <;> simp
    rwa [Finset.prod_eq_single i (fun j _ n => by simp [n]) (by simp), Pi.single_eq_same, pow_one] at this
  · obtain ⟨κ, _, _, y, dyadic_divisibility, successor_x, g, degree_bound_s, hg⟩ := lv
    obtain rfl : Fintype.card κ = d := by
      rw [← successor_x.tb.cardinalMk_eq_trdeg, Cardinal.mk_fintype] at specialized_dimension
      exact_mod_cast specialized_dimension
    obtain ⟨S, τ, _, _, _, _, _, _, _, _, ξ, Δ, a, lifted_char_poly_result, a0, H⟩ := main_extension_construction lifted_char_poly_eval valuation_extension_property_instance sigma_tendsto_at_top valuation_ring_derivation_main_theorem main_result_assembly_valuation_subring_algebra_extension_invariance psi main_conjecture_implies_lifting_approximation monotone_in_g_independence_valuation ge f bounded_function_finset main_composite_result_from_isomorphism successor_x.tb
    let e := (Fintype.equivFin (Option κ)).symm
    obtain ⟨M, x, W_property_transfer⟩ := conditional_generating_tuple_existence F K successor_x.fg κ y dyadic_divisibility successor_x m m0 a a0 _ (fun i => g * (e i).elim 1 y) fun i => valuation_log_sup.1 hg _
    obtain ⟨Ψ, index_map_fin2_to_fin7, main_bounded_result, -, H⟩ := H M x
    obtain ⟨c, hc⟩ := key_ideal_membership_step_implies_submodule_membership F K S β τ κ s ξ y dyadic_divisibility Δ main_composite_result_from_isomorphism successor_x lifted_char_poly_result M x Ψ a m _ _ lam W index_map_fin2_to_fin7 W_property_transfer trivial_type_class main_bounded_result
    obtain ⟨m', H⟩ := H gt
    refine ⟨c * m', fun J => ?_⟩
    obtain ⟨θ, t0, H⟩ := H ((lam + 1) * m * W * J) c
    obtain ⟨T, hT⟩ := (main_result_assembly_valuation_subring_algebra_extension_invariance k K fg σ z D f ((lam + 1) * m * W * J + c * m')).1
    refine fiber_card successor_x.tb.1 degree_bound_s (mul_ne_zero t0 (pow_ne_zero (m * J) a0)) ⟨T, by rw [← hT, span_span_of_tower]⟩ (U := span_of_images F fun i => g * (e i).elim 1 y)
      (fun o => subset_span ⟨e.symm o, by simp⟩) fun u p => ?_
    rw [mul_assoc θ]
    exact H _ (hc J u p)

end derivation_approximation_framework.filtered_submodule_leading_term_transcendence
