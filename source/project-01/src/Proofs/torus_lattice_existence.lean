import Proofs.theta_abelian_heights
import Proofs.local_to_global_loc
import Proofs.theta_function_lattice_bounds
import Proofs.teichmuller_polarization
import Proofs.gaussian_class_analytic
import Proofs.scheme_spec_valuation
set_option autoImplicit false

noncomputable section
namespace theta_abelian_variety_heights.P.spec_lattice_torus
open Matrix
open group_action_lifting.T (lattice_relation_data theta_character_structure theta_function_transformation_theta_function_analytic_lattice T_analytic_structure subfield_bounded_by_D_w fiber_structure)
open ring_automorphism_lifting.K (symmetric_positive_definite_imaginary V affine_transform sym)

theorem finite_index_reduction {g : ℕ} {ι : Type} [Fintype ι] {Λ : AddSubgroup (Fin g → ℂ)} {X : (Fin g → ℂ) → ι → ℂ} (h : T_analytic_structure (RingHom.id ℂ) Λ X) :
    ∃ (n : ℕ) (f : (Fin g → ℂ) → Fin n → ℂ), T_analytic_structure (RingHom.id ℂ) Λ f := by
  obtain ⟨h1, h2, h3⟩ := reindexing_differentiable_family (Fintype.equivFin ι).symm h.diff
  exact ⟨_, fun z => X z ∘ (Fintype.equivFin ι).symm, h1, fun z e => h.ne z ((h2 (X z) 0).1 e),
    fun z w => (exists_congr fun c => h2 (X z) (c • X w)).trans (h.inj z w),
    fun z t c e => h.injective_linear_preserves_rank z t c ((h2 _ (c • X z)).1 ((h3 z t).symm.trans e)), h.compact_set_of_matrices,
    fun z _ _ _ => ⟨1, X z ∘ (Fintype.equivFin ι).symm, (one_smul ℂ (X z ∘ (Fintype.equivFin ι).symm)).symm⟩⟩

theorem tor (polarization_existence_assertion : theta_abelian_variety_heights.polarization_existence_theta_abelian_variety_heights) {g m : ℕ} {T : Type} [AddGroup T] (u : (Fin g → ℂ) →+ T) (k : lattice_relation_data u.ker) (mem : T → Fin m → Prop) (val : T → Fin m → Fin m → ℂ)
    (h0 : ∀ P, ∃ j, mem P j) (h1 : ∀ P j, mem P j → val P j j = 1) (h2 : ∀ P j i, mem P j → val P j i ≠ 0 → mem P i)
    (h3 : ∀ P i j k, mem P i → mem P j → val P j k = val P j i * val P i k) (h4 : ∀ P Q j, mem P j → mem Q j → (∀ i, val P j i = val Q j i) → P = Q)
    (h5 : ∀ j i, IsOpen {z | mem (u z) j} ∧ DifferentiableOn ℂ (fun z => val (u z) j i) {z | mem (u z) j}) :
    ∃ (Ω N : Matrix (Fin g) (Fin g) ℂ) (n : ℕ) (j : V (Fin g) →+ T) (Λ : AddSubgroup (Fin g → ℂ)) (H : Matrix (Fin g) (Fin g) ℂ) (ϑ : (Fin g → ℂ) → Fin m → ℂ),
      symmetric_positive_definite_imaginary Ω ∧ N.det ≠ 0 ∧ n ≠ 0 ∧ (∀ a, j a = u (N *ᵥ affine_transform Ω a)) ∧ j.ker ≤ fiber_structure g ∧ (∀ l ∈ fiber_structure g, j (n • l) = 0) ∧ (∀ z, z ∈ Λ ↔ u (N *ᵥ z) = 0) ∧ lattice_relation_data Λ ∧
      (∃ (n : ℕ) (Λ' : AddSubgroup (Fin g → ℂ)) (f : (Fin g → ℂ) → Fin n → ℂ), Λ ≤ Λ' ∧ T_analytic_structure (RingHom.id ℂ) Λ' f) ∧ theta_function_transformation_theta_function_analytic_lattice Λ H ϑ ∧
      (∀ a b, (subfield_bounded_by_D_w H (affine_transform Ω a) (affine_transform Ω b)).im = sym a b) ∧ (∀ z, ϑ z ≠ 0) ∧ (∀ z w (κ : ℂ), ϑ z = κ • ϑ w → z - w ∈ Λ) ∧
      ∀ z i, mem (u (N *ᵥ z)) i → ∃ κ : ℂ, κ ≠ 0 ∧ ϑ z = κ • val (u (N *ᵥ z)) i := by
  have bound_card_product_function_space : theta_character_structure u.ker fun (W : Set (Fin g → ℂ)) (q : (Fin g → ℂ) → Fin m → ℂ) => ∃ j, W = {z | mem (u z) j} ∧ q = fun z => val (u z) j := by
    refine ⟨fun x => ?_, ?_, ?_, ?_⟩
    · obtain ⟨j, hj⟩ := h0 (u x)
      exact ⟨{z | mem (u z) j}, fun z => val (u z) j, hj, j, rfl, rfl⟩
    · rintro _ _ ⟨j, rfl, rfl⟩
      exact ⟨(h5 j j).1, differentiableOn_pi.2 fun i => (h5 j i).2, modified_evaluation_map (j := j) (h5 j j).1 fun z hz => h1 (u z) j hz⟩
    · rintro _ _ _ _ ⟨j, rfl, rfl⟩ ⟨j', rfl, rfl⟩
      exact ⟨fun z => val (u z) j' j, (h5 j' j).2.mono Set.inter_subset_right, fun z hz => funext fun i => h3 (u z) j j' i hz.1 hz.2⟩
    · rintro l hl _ _ ⟨j, rfl, rfl⟩
      have e : ∀ z, u (z + l) = u z := fun z => by rw [map_add, show u l = 0 from hl, add_zero]
      exact ⟨j, Set.ext fun z => iff_of_eq (congrArg (mem · j) (e z)), funext fun z => congrArg (val · j) (e z)⟩
  obtain ⟨H, ϑ, fin_measurable, h_threshold_pos⟩ := bound_card_product_function_space.root_element k
  have t1 : ∀ z i, mem (u z) i → ∃ κ : ℂ, κ ≠ 0 ∧ ϑ z = κ • val (u z) i := fun z i p => h_threshold_pos _ _ ⟨i, rfl, rfl⟩ z p
  have t2 : ∀ z, ϑ z ≠ 0 := fun z e => by
    obtain ⟨j, hj⟩ := h0 (u z)
    obtain ⟨κ, n, p⟩ := t1 z j hj
    have e1 : κ * val (u z) j j = 0 := congrFun (p.symm.trans e) j
    rw [h1 _ j hj, mul_one] at e1
    exact n e1
  have bound_on_bind_one_pow_height_bound_parameters : ∀ z w (κ : ℂ), ϑ z = κ • ϑ w → u z = u w := fun z w κ e => by
    obtain ⟨i, hi⟩ := h0 (u z)
    obtain ⟨j, hj⟩ := h0 (u w)
    obtain ⟨a, ha, p⟩ := t1 z i hi
    obtain ⟨b, -, q⟩ := t1 w j hj
    rw [p, q] at e
    exact G_base_constant mem val h1 h2 h3 h4 hi hj ha e
  obtain ⟨p1, p2, main_composite_result_height_bounds⟩ := fin_measurable.to_nat_primrec k fun e => t2 0 (congrFun e 0)
  obtain ⟨Ω, N, n, sg, dt, n0, f1, f2, pair_three_eq_not⟩ := polarization_existence_assertion g u.ker H k (pderiv_lift_coeff u.ker k.1 p1 fun v ratio_le_sum_cross =>
    (bound_on_bind_one_pow_height_bound_parameters v 0 1 (by rw [one_smul, ← main_composite_result_height_bounds v ratio_le_sum_cross 0, zero_add])).trans (map_zero u)) p2
  obtain ⟨P, hP⟩ := sg.lift_equiv_from_images
  obtain ⟨j, Λ, hj, hΛ⟩ := hom u N P
  rw [hP] at hj
  obtain ⟨Λ', l1, sum_type_cardinality_bound⟩ := group_action_lifting.T.exists_perfect_closure_with_property sg
  obtain ⟨n', f, H1_pi_plus_terms_le_exp_T⟩ := finite_index_reduction sum_type_cardinality_bound
  have e : ∀ z y, subfield_bounded_by_D_w (Nᴴ * H * N) z y = subfield_bounded_by_D_w H (N *ᵥ z) (N *ᵥ y) := main_result_6_2 H N
  refine ⟨Ω, N, n, j, Λ, Nᴴ * H * N, fun z => ϑ (N *ᵥ z), sg, dt, n0, hj, fun a ha => f1 a ((hj a).symm.trans ha), fun l hl => (hj _).trans (f2 l hl), hΛ,
    lattice_span dt u.ker Λ hΛ k, ⟨n', Λ', f, fun z hz => ?_, H1_pi_plus_terms_le_exp_T⟩, ⟨isHermitian_conjTranspose_mul_mul N fin_measurable.star_self_adjoint_expression, triple_span_set N fin_measurable.diff, fun l hl => ?_⟩,
    fun a b => by rw [e, pair_three_eq_not], fun z => t2 _, fun z w κ q => (hΛ _).2 ?_, fun z i => t1 _ i⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP] at hz ⊢
    exact (l1 a).2 (f1 a ((hΛ _).1 hz))
  · obtain ⟨χ, c1, c2⟩ := fin_measurable.affine_transform (N *ᵥ l) ((hΛ l).1 hl)
    refine ⟨χ, c1, fun z => ?_⟩
    rw [e, e]
    exact (congrArg ϑ (mulVec_add N z l)).trans (c2 _)
  · rw [mulVec_sub, map_sub, bound_on_bind_one_pow_height_bound_parameters _ _ κ q, sub_self]

end theta_abelian_variety_heights.P.spec_lattice_torus
