module
public import Proofs.valuation_polynomial_eliminability

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.integral_over_ideal
open MvPolynomial NumberField

section Values
variable {K F : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F)

theorem val_agrees_with_phi_valuation_filtration_derivatives {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := dif_pos h

theorem valuation_preserves_multiplication_valuation_ring_hom_and_derivations {y y' : K} (h : y ∈ z.A) (h' : y' ∈ z.A) : z.val (y * y') = z.val y * z.val y' := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z (mul_mem h h'), val_agrees_with_phi_valuation_filtration_derivatives z h, val_agrees_with_phi_valuation_filtration_derivatives z h', ← map_mul]
  rfl

theorem val_neg_on_sub {y : K} (h : y ∈ z.A) : z.val (-y) = -z.val y := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z (neg_mem h), val_agrees_with_phi_valuation_filtration_derivatives z h, ← map_neg]
  rfl

theorem valuation_maps_one_to_one_valuation_ring_hom_and_derivations : z.val 1 = 1 := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z z.A.one_mem]
  exact map_one z.φ

theorem val_subtype_coe (y : z.A) : z.val (z.A.subtype y) = z.φ y := dif_pos y.2

theorem valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations : z.val 0 = 0 := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z z.A.zero_mem]
  exact map_zero z.φ

end Values

section affine_open_section
variable {γ ι S S' : Type} [CommRing S] [CommRing S']

theorem mv_eval_map_commutes (k : S →+* S') (c : γ → S) (x : ι → S) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    k (ring_hom_from_pq c x f) = ring_hom_from_pq (k ∘ c) (k ∘ x) f := by
  simp only [ring_hom_from_pq, coe_eval₂Hom]
  rw [eval₂_comp_left, Sum.comp_elim, RingHom.ext_int (k.comp (Int.castRingHom S)) (Int.castRingHom S')]

theorem poly_eval_map_commutes (k : S →+* S') (c : γ → S) (x : ι → S) (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    k (poly_eval_via_split_hom c x Θ a) = poly_eval_via_split_hom (k ∘ c) (k ∘ x) (k Θ) a := by
  unfold poly_eval_via_split_hom
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun f => mv_eval_map_commutes k c x f

theorem ring_hom_comm_aeval (k : S →+* S') (c : γ → S) (g : MvPolynomial γ ℤ) : k (aeval c g) = aeval (k ∘ c) g := by
  rw [aeval_def, aeval_def, eval₂_comp_left, RingHom.ext_int (k.comp (algebraMap ℤ S)) (algebraMap ℤ S')]

end affine_open_section

section absolute_value_and_determinant_bounds
variable {K F γ ι : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) (c : γ → K) (x : ι → K)
  (hc : ∀ g, c g ∈ z.A) (hx : ∀ i, x i ∈ z.A)
include hc hx

theorem mv_eval_in_subring_polynomial_eliminability (f : MvPolynomial (γ ⊕ ι) ℤ) :
    ring_hom_from_pq c x f ∈ z.A ∧ z.val (ring_hom_from_pq c x f) = ring_hom_from_pq (z.val ∘ c) (z.val ∘ x) f := by
  have e := mv_eval_map_commutes z.A.subtype (fun g => (⟨c g, hc g⟩ : z.A)) (fun i => (⟨x i, hx i⟩ : z.A)) f
  rw [show (z.A.subtype ∘ fun g => (⟨c g, hc g⟩ : z.A)) = c from funext fun _ => rfl,
    show (z.A.subtype ∘ fun i => (⟨x i, hx i⟩ : z.A)) = x from funext fun _ => rfl] at e
  rw [← e]
  refine ⟨Subtype.property _, ?_⟩
  rw [val_subtype_coe, mv_eval_map_commutes, show (z.φ ∘ fun g => (⟨c g, hc g⟩ : z.A)) = z.val ∘ c from funext fun g => (val_agrees_with_phi_valuation_filtration_derivatives z (hc g)).symm,
    show (z.φ ∘ fun i => (⟨x i, hx i⟩ : z.A)) = z.val ∘ x from funext fun i => (val_agrees_with_phi_valuation_filtration_derivatives z (hx i)).symm]

theorem poly_eval_in_subring (Θ : K) (hΘ : Θ ∈ z.A) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    poly_eval_via_split_hom c x Θ a ∈ z.A ∧ z.val (poly_eval_via_split_hom c x Θ a) = poly_eval_via_split_hom (z.val ∘ c) (z.val ∘ x) (z.val Θ) a := by
  have e := poly_eval_map_commutes z.A.subtype (fun g => (⟨c g, hc g⟩ : z.A)) (fun i => (⟨x i, hx i⟩ : z.A)) ⟨Θ, hΘ⟩ a
  rw [show (z.A.subtype ∘ fun g => (⟨c g, hc g⟩ : z.A)) = c from funext fun _ => rfl,
    show (z.A.subtype ∘ fun i => (⟨x i, hx i⟩ : z.A)) = x from funext fun _ => rfl,
    show z.A.subtype ⟨Θ, hΘ⟩ = Θ from rfl] at e
  rw [← e]
  refine ⟨Subtype.property _, ?_⟩
  rw [val_subtype_coe, poly_eval_map_commutes, show (z.φ ∘ fun g => (⟨c g, hc g⟩ : z.A)) = z.val ∘ c from funext fun g => (val_agrees_with_phi_valuation_filtration_derivatives z (hc g)).symm,
    show (z.φ ∘ fun i => (⟨x i, hx i⟩ : z.A)) = z.val ∘ x from funext fun i => (val_agrees_with_phi_valuation_filtration_derivatives z (hx i)).symm,
    ← val_agrees_with_phi_valuation_filtration_derivatives z hΘ]

end absolute_value_and_determinant_bounds

theorem val_aeval_on_A {K F γ : Type} [Field K] [Field F] (z : valuation_data_diophantine_approximation_framework_2 K F) (c : γ → K) (hc : ∀ g, c g ∈ z.A)
    (g : MvPolynomial γ ℤ) : aeval c g ∈ z.A ∧ z.val (aeval c g) = aeval (z.val ∘ c) g := by
  have e := ring_hom_comm_aeval z.A.subtype (fun j => (⟨c j, hc j⟩ : z.A)) g
  rw [show (z.A.subtype ∘ fun j => (⟨c j, hc j⟩ : z.A)) = c from funext fun _ => rfl] at e
  rw [← e]
  refine ⟨Subtype.property _, ?_⟩
  rw [val_subtype_coe, ring_hom_comm_aeval, show (z.φ ∘ fun j => (⟨c j, hc j⟩ : z.A)) = z.val ∘ c from funext fun j => (val_agrees_with_phi_valuation_filtration_derivatives z (hc j)).symm]

theorem wronskian_perm_sign {K : Type} [Field K] [CharZero K] {s : ℕ} (d : Fin s → Derivation ℚ K K) (u : Fin s → K)
    (π : Equiv.Perm (Fin s)) : wronskian_determinant_diophantine_approximation_framework_2_2 d (u ∘ π) = ((Equiv.Perm.sign π : ℤ) : K) * wronskian_determinant_diophantine_approximation_framework_2_2 d u := by
  unfold wronskian_determinant_diophantine_approximation_framework_2_2
  exact Matrix.det_permute' π (Matrix.of fun a i => d a (u i) / u i)

theorem wronskian_perm_up_to_sign {K : Type} [Field K] [CharZero K] {s : ℕ} (d : Fin s → Derivation ℚ K K)
    (u : Fin s → K) (π : Equiv.Perm (Fin s)) : wronskian_determinant_diophantine_approximation_framework_2_2 d (u ∘ π) = wronskian_determinant_diophantine_approximation_framework_2_2 d u ∨ wronskian_determinant_diophantine_approximation_framework_2_2 d (u ∘ π) = -wronskian_determinant_diophantine_approximation_framework_2_2 d u := by
  rw [wronskian_perm_sign]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]

theorem wronskian_model_implies_conclusion : model_implies_conclusion := by
  intro model 𝒟 gate X hs B _ ξ _ hξ
  classical
  obtain ⟨t, hgen⟩ := X.fg_condition
  let c : {y // y ∈ t} → X.K := Subtype.val
  have hκ : X.κ = IntermediateField.adjoin ℚ (Set.range c) := by
    rw [← hgen]
    congr 1
    ext y
    simp [c]
  obtain ⟨Φ, B', _, _, 𝓜, ϑ, v, germ_weighted_count, hcomplete, hdl, hW, slope_eq_lambda, hph, hfr⟩ := model X hs _ c hκ B ξ hξ
  choose node perm hπ using hfr
  let G : Finset X.K := t ∪ Finset.univ.image X.T ∪ {ϑ, (ring_hom_from_pq c X.T 𝓜.dl)⁻¹} ∪ Finset.univ.image v ∪
    Finset.univ.image (fun p : B × Fin X.s => ξ p.1 p.2) ∪ Finset.univ.image (fun β => wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β))
  refine ⟨t, G, fun y hy => ?_, fun y hy => by simp [G, hy], fun i => by simp [G], ?_⟩
  · rw [← hgen]
    exact IntermediateField.subset_adjoin ℚ _ hy
  intro δ hδ C
  obtain ⟨e, he⟩ := gate _ Φ B' X.s 𝓜 (ideal_of_evaluation_map c) hs germ_weighted_count hcomplete δ hδ C
  refine ⟨e, fun d hd r hr => ?_⟩
  obtain ⟨ρ, hρ, hF⟩ := he d hd r hr
  refine ⟨ρ, hρ, fun F _ _ total_coeff_degree z J hA hdisc hS hC a b hsum => ?_⟩
  have hc : ∀ g, c g ∈ z.A := fun g => hA _ (by simp [G, c])
  have hT : ∀ i, X.T i ∈ z.A := fun i => hA _ (by simp [G])
  have h_threshold_pos : ϑ ∈ z.A := hA _ (by simp [G])
  have hinv : (ring_hom_from_pq c X.T 𝓜.dl)⁻¹ ∈ z.A := hA _ (by simp [G])
  have boolean_component_weight : ∀ f, v f ∈ z.A := fun f => hA _ (by simp [G])
  have hL : ∀ β, wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β) ∈ z.A := fun β => hA _ (by simp [G])
  obtain ⟨unit_in_group, h_elim⟩ := mv_eval_in_subring_polynomial_eliminability z c X.T hc hT 𝓜.dl
  have h_is_unit_eval_2 : ring_hom_from_pq (z.val ∘ c) (z.val ∘ X.T) 𝓜.dl ≠ 0 := by
    rw [← h_elim]
    intro h0
    have h1 := valuation_preserves_multiplication_valuation_ring_hom_and_derivations z unit_in_group hinv
    rw [mul_inv_cancel₀ hdl, valuation_maps_one_to_one_valuation_ring_hom_and_derivations, h0, zero_mul] at h1
    exact one_ne_zero h1
  have h_t_mem_invariant : ideal_vanishes_at_point_diophantine_approximation_framework_2_2 (ideal_of_evaluation_map c) (z.val ∘ c) := by
    intro g hg
    rw [← (val_aeval_on_A z c hc g).2, (RingHom.mem_ker).1 hg, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations]
  have hW' : poly_eval_via_split_hom (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) 𝓜.W = 0 := by
    rw [← (poly_eval_in_subring z c X.T hc hT ϑ h_threshold_pos 𝓜.W).2, hW, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations]
  have h_eval_split_2 : ∀ f, ring_hom_from_pq (z.val ∘ c) (z.val ∘ X.T) 𝓜.dl * (z.val ∘ v) f =
      poly_eval_via_split_hom (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) (𝓜.el f) := by
    intro f
    rw [← h_elim, ← (poly_eval_in_subring z c X.T hc hT ϑ h_threshold_pos (𝓜.el f)).2, ← slope_eq_lambda f, Function.comp_apply,
      valuation_preserves_multiplication_valuation_ring_hom_and_derivations z unit_in_group (boolean_component_weight f)]
  have hj : ∀ β, (z.val (v (𝓜.lattice_elem_from_scalars (node β))))⁻¹ = z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β)) ∨
      (z.val (v (𝓜.lattice_elem_from_scalars (node β))))⁻¹ = -z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β)) := by
    intro β
    have h1 := hph (node β)
    rw [hπ β] at h1
    rcases wronskian_perm_up_to_sign X.D (ξ β) (perm β) with h | h <;> rw [h] at h1
    · left
      apply inv_eq_of_mul_eq_one_right
      rw [← valuation_preserves_multiplication_valuation_ring_hom_and_derivations z (boolean_component_weight _) (hL β), h1, valuation_maps_one_to_one_valuation_ring_hom_and_derivations]
    · right
      apply inv_eq_of_mul_eq_one_right
      rw [← val_neg_on_sub z (hL β), ← valuation_preserves_multiplication_valuation_ring_hom_and_derivations z (boolean_component_weight _) (neg_mem (hL β)), h1, valuation_maps_one_to_one_valuation_ring_hom_and_derivations]
  have hw : ∀ (w : AbsoluteValue F ℝ) β,
      w (z.val (v (𝓜.lattice_elem_from_scalars (node β))))⁻¹ = w (z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β))) := by
    intro w β
    rcases hj β with h | h <;> rw [h]
    exact w.map_neg _
  have h_place_bound_2 : ∀ (p : InfinitePlace F) β,
      p (z.val (v (𝓜.lattice_elem_from_scalars (node β))))⁻¹ = p (z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β))) := fun p β => hw p.1 β
  have h_forall_place : ∀ (p : FinitePlace F) β,
      p (z.val (v (𝓜.lattice_elem_from_scalars (node β))))⁻¹ = p (z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β))) := fun p β => hw p.1 β
  have h_nilpotent_3 : ∀ (w : FinitePlace F) β,
      (∃ i, w (z.val (v (𝓜.fr (node β) i))) ≠ 1) ↔ ∃ i, w (z.val (ξ β i)) ≠ 1 := by
    intro w β
    have h : ∀ i, v (𝓜.fr (node β) i) = ξ β (perm β i) := fun i => congrFun (hπ β) i
    simp only [h]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨_, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨(perm β).symm i, by simpa using hi⟩
  have hsum' : height_sum_diophantine_approximation_framework_2_2 (fun β => (z.val (v (𝓜.lattice_elem_from_scalars β)))⁻¹) (fun β i => z.val (v (𝓜.fr β i))) (node ∘ a)
      (node ∘ b) = height_sum_diophantine_approximation_framework_2_2 (fun β => z.val (wronskian_determinant_diophantine_approximation_framework_2_2 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b := by
    unfold height_sum_diophantine_approximation_framework_2_2
    congr 1
    · refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Function.comp_apply]
      rw [h_place_bound_2]
    · refine finsum_congr fun w => ?_
      simp only [Function.comp_apply]
      rw [h_forall_place]
      congr 1
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd ((h_nilpotent_3 w (b w)).1 h1) h2
      · exact absurd ((h_nilpotent_3 w (b w)).2 h2) h1
      · rfl
  exact hF F total_coeff_degree J (z.val ∘ c) (z.val ∘ X.T) (z.val ϑ) (z.val ∘ v) hdisc h_t_mem_invariant (fun g => hS _ g.2)
    (hC _ (by simp [G])) (fun f => hC _ (by simp [G])) h_is_unit_eval_2 hW' h_eval_split_2 (node ∘ a) (node ∘ b) (hsum.trans_eq hsum'.symm)

end bounded_height_framework.V.integral_over_ideal
