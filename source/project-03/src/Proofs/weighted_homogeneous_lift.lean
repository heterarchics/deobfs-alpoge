module
public import Proofs.admissible_structure

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data

open MvPolynomial descent_data_frobenius_lifting

namespace weighted_homogeneous_quotient_lift

structure weighted_homogeneous_solution_structure {𝒞 : Cone} {g : ℕ} (𝓗 : cone_polynomial_data 𝒞 g) {k : Type} [Field k]
    (root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (p b : ℕ) (ω : k) (P : 𝓗.labeling_data k) : Prop where
  weight : ∀ l f e, (P.const l f e).IsWeightedHomogeneous 𝒞.action_2 (p * (𝒞.k₁ + 1) + b) ∧
    ∀ c, (P.lin l f e c).IsWeightedHomogeneous 𝒞.action_2 (p * 𝒞.k₁ + b)
  f_is_additive : ∀ (S : Type) [CommRing S] [Algebra k S] (x : 𝒞.θ ⊕ 𝒞.η → S), 𝓗.is_open_point x →
    aeval x root = algebraMap k S ω → P.labeling_properties p x
  rank : ∀ x : 𝒞.θ ⊕ 𝒞.η → k, 𝓗.is_open_point x → aeval x root = ω → ∀ f E₀,
    aeval x (𝒞.W f * 𝓗.D E₀) ≠ 0 → ∀ ξ, LinearIndependent k fun j l => P.branch_scalar x ξ l f (E₀ j)

private theorem fermat_quotient_zero_right (p : ℕ) {K : Type} [CommRing K] (a : K) : fermat_quotient_sum p a 0 = 0 :=
  Finset.sum_eq_zero fun i hi => by
    rw [zero_pow (Nat.sub_pos_of_lt (Finset.mem_Ioo.1 hi).2).ne', mul_zero, zero_mul]

section Part

variable {𝒞 : Cone} {k : Type} [Field k] {J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)}
  {𝒮 : graded_ring_data k} {𝒜 : extended_polynomial_valuation_conditions 𝒮} (π : 𝒞.cone_structure_gaussian_theta_transformations_2 J 𝒜)

private theorem kernel_membership_implies_vanishing {A : Type} [CommRing A] [Algebra k A] {z : 𝒞.θ ⊕ 𝒞.η → A}
    (hz : ∀ G ∈ 𝒞.I, aeval z G = 0) (left_kernel_of_one_minus_eps : ∀ G ∈ J, aeval z G = 0) :
    ∀ G ∈ RingHom.ker π.alg_hom, aeval z G = 0 := fun G hG => by
  rw [π.kernel_eq_ideal_map] at hG
  refine (sup_le ?_ ?_ : 𝒞.I.map (map (Int.castRingHom k)) ⊔ J ≤ RingHom.ker (aeval z)) hG
  · rw [Ideal.map_le_iff_le_comap]
    intro G hG
    rw [Ideal.mem_comap, RingHom.mem_ker, ← algebraMap_int_eq, aeval_map_algebraMap]
    exact hz G hG
  · exact fun G hG => RingHom.mem_ker.mpr (left_kernel_of_one_minus_eps G hG)

private def nsmul_map_descent {A : Type} [CommRing A] [Algebra k A] (z : 𝒞.θ ⊕ 𝒞.η → A)
    (hz : ∀ G ∈ 𝒞.I, aeval z G = 0) (left_kernel_of_one_minus_eps : ∀ G ∈ J, aeval z G = 0) : 𝒮.Red →ₐ[k] A :=
  (Ideal.Quotient.liftₐ (RingHom.ker π.alg_hom) (aeval z) (kernel_membership_implies_vanishing π hz left_kernel_of_one_minus_eps)).comp
    (Ideal.quotientKerAlgEquivOfSurjective π.surjective_lift_x).symm.toAlgHom

variable {A : Type} [CommRing A] [Algebra k A] {z : 𝒞.θ ⊕ 𝒞.η → A}
  (hz : ∀ G ∈ 𝒞.I, aeval z G = 0) (left_kernel_of_one_minus_eps : ∀ G ∈ J, aeval z G = 0)

private theorem lifted_hom_agrees_with_aeval (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k) :
    nsmul_map_descent π z hz left_kernel_of_one_minus_eps (π.alg_hom G) = aeval z G := by
  have h : (Ideal.quotientKerAlgEquivOfSurjective π.surjective_lift_x).symm (π.alg_hom G) =
      Ideal.Quotient.mk _ G := (AlgEquiv.symm_apply_eq _).mpr rfl
  show Ideal.Quotient.liftₐ (RingHom.ker π.alg_hom) (aeval z) (kernel_membership_implies_vanishing π hz left_kernel_of_one_minus_eps)
    ((Ideal.quotientKerAlgEquivOfSurjective π.surjective_lift_x).symm (π.alg_hom G)) = _
  rw [h]
  rfl

private theorem lifted_hom_on_reduced_polynomial (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    nsmul_map_descent π z hz left_kernel_of_one_minus_eps (𝒮.red (π.toBase G)) = aeval z G := by
  rw [π.red_map_eq, lifted_hom_agrees_with_aeval, ← algebraMap_int_eq, aeval_map_algebraMap]

include hz left_kernel_of_one_minus_eps in
private theorem non_indexed_weight_vanishes {φ : 𝒞.Φ} (hφ : φ ∉ Set.range π.index) : aeval z (𝒞.W φ) = 0 := by
  have h := congrArg (nsmul_map_descent π z hz left_kernel_of_one_minus_eps) (π.cone_weight_vanish φ hφ)
  rwa [lifted_hom_agrees_with_aeval, map_zero, ← algebraMap_int_eq, aeval_map_algebraMap] at h

private def surj_inv_preimage_polynomial (w : 𝒮.Base) : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ :=
  Function.surjInv π.frame_integral_ring_hom_surjective w

private theorem to_base_lift_section (w : 𝒮.Base) : π.toBase (surj_inv_preimage_polynomial π w) = w :=
  Function.surjInv_eq _ _

private theorem to_base_kernel_in_ideal {G G' : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ}
    (h : π.toBase G = π.toBase G') : G - G' ∈ 𝒞.I := by
  rw [← π.ker_eq_ideal, RingHom.mem_ker, map_sub, h, sub_self]

include hz in
private theorem delta_factors_through_to_base {p : ℕ} {δ : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ → A} (hδ : is_good_delta p 𝒞.I z δ)
    {G G' : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ} (h : π.toBase G = π.toBase G') : δ G = δ G' := by
  have hH := to_base_kernel_in_ideal π h
  have h1 := hδ.1.map_add G' (G - G')
  rw [show G' + (G - G') = G by ring, hδ.2 _ hH] at h1
  have h0 : aeval z (G - G') = 0 := hz _ hH
  rw [h1]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h0, fermat_quotient_zero_right, mul_zero, add_zero,
    sub_zero]

private theorem derivation_lift_well_defined {p : ℕ} {δ : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ → A} (hδ : is_good_delta p 𝒞.I z δ) :
    p_derivative_structure p ((nsmul_map_descent π z hz left_kernel_of_one_minus_eps : 𝒮.Red →+* A).comp 𝒮.red) 1 fun w => δ (surj_inv_preimage_polynomial π w) := by
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · obtain ⟨G, rfl⟩ := π.frame_integral_ring_hom_surjective a
    obtain ⟨H, rfl⟩ := π.frame_integral_ring_hom_surjective b
    simp only [RingHom.comp_apply, RingHom.coe_coe, lifted_hom_on_reduced_polynomial]
    rw [delta_factors_through_to_base π hz hδ (G := surj_inv_preimage_polynomial π _) (G' := G + H)
        (by rw [to_base_lift_section, map_add]),
      delta_factors_through_to_base π hz hδ (to_base_lift_section π _), delta_factors_through_to_base π hz hδ (to_base_lift_section π _),
      hδ.1.map_add]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  · obtain ⟨G, rfl⟩ := π.frame_integral_ring_hom_surjective a
    obtain ⟨H, rfl⟩ := π.frame_integral_ring_hom_surjective b
    simp only [RingHom.comp_apply, RingHom.coe_coe, lifted_hom_on_reduced_polynomial]
    rw [delta_factors_through_to_base π hz hδ (G := surj_inv_preimage_polynomial π _) (G' := G * H)
        (by rw [to_base_lift_section, map_mul]),
      delta_factors_through_to_base π hz hδ (to_base_lift_section π _), delta_factors_through_to_base π hz hδ (to_base_lift_section π _),
      hδ.1.map_mul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

private def edge_point (z v : 𝒞.θ ⊕ 𝒞.η → A) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) : A :=
  ∑ l, v l * aeval z (pderiv l G)

private theorem formal_deriv_sub (v : 𝒞.θ ⊕ 𝒞.η → A) (G H : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    edge_point z v (G - H) = edge_point z v G - edge_point z v H := by
  simp only [edge_point, map_sub, mul_sub, Finset.sum_sub_distrib]

private theorem formal_deriv_add (v : 𝒞.θ ⊕ 𝒞.η → A) (G H : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    edge_point z v (G + H) = edge_point z v G + edge_point z v H := by
  simp only [edge_point, map_add, mul_add, Finset.sum_add_distrib]

private theorem formal_deriv_mul_leibniz (v : 𝒞.θ ⊕ 𝒞.η → A) (G H : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    edge_point z v (G * H) = aeval z G * edge_point z v H + aeval z H * edge_point z v G := by
  simp only [edge_point, Derivation.leibniz, smul_eq_mul, map_add, map_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun l _ => by ring

private theorem formal_deriv_variable (v : 𝒞.θ ⊕ 𝒞.η → A) (c : 𝒞.θ ⊕ 𝒞.η) : edge_point z v (X c) = v c := by
  simp [edge_point, pderiv_X, Pi.single_apply]

private def base_to_add_hom (v : 𝒞.θ ⊕ 𝒞.η → A) (boolean_component_weight : cone_polynomial_data.busemann_retraction_structure 𝒞 z v) : 𝒮.Base →+ A :=
  AddMonoidHom.mk' (fun w => edge_point z v (surj_inv_preimage_polynomial π w)) fun a b => by
    have key : ∀ {G G'}, π.toBase G = π.toBase G' → edge_point z v G = edge_point z v G' := fun h =>
      sub_eq_zero.mp (by rw [← formal_deriv_sub]; exact boolean_component_weight _ (to_base_kernel_in_ideal π h))
    rw [← formal_deriv_add]
    exact key (by rw [to_base_lift_section, map_add, to_base_lift_section, to_base_lift_section])

private theorem base_to_add_hom_apply (v : 𝒞.θ ⊕ 𝒞.η → A) (boolean_component_weight : cone_polynomial_data.busemann_retraction_structure 𝒞 z v)
    (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) : base_to_add_hom π v boolean_component_weight (π.toBase G) = edge_point z v G :=
  sub_eq_zero.mp (by
    rw [show base_to_add_hom π v boolean_component_weight (π.toBase G) = edge_point z v (surj_inv_preimage_polynomial π (π.toBase G)) from rfl,
      ← formal_deriv_sub]
    exact boolean_component_weight _ (to_base_kernel_in_ideal π (to_base_lift_section π _)))

end Part

private theorem aeval_root_vanishes_on_ideal {𝒞 : Cone} {k : Type} [Field k]
    {root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ} {A : Type} [CommRing A] [Algebra k A]
    {z : 𝒞.θ ⊕ 𝒞.η → A} {ω : k} (h : aeval z root = algebraMap k A ω) :
    ∀ G ∈ 𝒞.root_ideal_span root ω, aeval z G = 0 := by
  refine fun G hG => (Ideal.span_le.mpr ?_ : 𝒞.root_ideal_span root ω ≤ RingHom.ker (aeval z)) hG
  rw [Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_sub, aeval_C,
    ← algebraMap_int_eq, aeval_map_algebraMap, h, sub_self]

section Lift

variable {𝒞 : Cone} {k : Type} [Field k] {J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)}
  {𝒮 : graded_ring_data k} {𝒜 : extended_polynomial_valuation_conditions 𝒮} (π : 𝒞.cone_structure_gaussian_theta_transformations_2 J 𝒜)

open Classical in
private def graded_component_lift_weighted_homogeneous_quotient_lift (d : ℕ) (c : 𝒮.Red) : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k :=
  if hc : c ∈ 𝒮.grade d then (π.zmodq_module_extension d c hc).choose else 0

private theorem graded_lift_weighted_homogeneous (d : ℕ) (c : 𝒮.Red) :
    (graded_component_lift_weighted_homogeneous_quotient_lift π d c).IsWeightedHomogeneous 𝒞.action_2 d := by
  unfold graded_component_lift_weighted_homogeneous_quotient_lift
  split_ifs with hc
  · exact (π.zmodq_module_extension d c hc).choose_spec.1
  · exact isWeightedHomogeneous_zero _ _ _

private theorem graded_lift_maps_back {d : ℕ} {c : 𝒮.Red} (hc : c ∈ 𝒮.grade d) :
    π.alg_hom (graded_component_lift_weighted_homogeneous_quotient_lift π d c) = c := by
  unfold graded_component_lift_weighted_homogeneous_quotient_lift
  rw [dif_pos hc]
  exact (π.zmodq_module_extension d c hc).choose_spec.2

variable {g : ℕ} {𝓗 : cone_polynomial_data 𝒞 g} {ℒ : Type} {d₀ d₁ : ℕ} {P₀ : ℒ → 𝒮.Frame → 𝓗.E → 𝒮.Red}
  {P : ℒ → 𝒮.Frame → 𝓗.E → 𝒮.Coord → 𝒮.Red}

variable (𝓗 d₀ d₁ P₀ P) in
open Classical in
private def heuristic_structure_instance : 𝓗.labeling_data k where
  Label := ℒ
  const l φ e := if hφ : ∃ f, π.index f = φ then graded_component_lift_weighted_homogeneous_quotient_lift π d₀ (P₀ l hφ.choose e) else 0
  lin l φ e c := if hφ : ∃ f, π.index f = φ then
    ∑ i ∈ Finset.univ.filter (fun i => π.good_pair_to_element hφ.choose i = c), graded_component_lift_weighted_homogeneous_quotient_lift π d₁ (P l hφ.choose e i)
    else 0

private theorem const_eval_indexed_frame (l : (heuristic_structure_instance π 𝓗 d₀ d₁ P₀ P).Label) (f : 𝒮.Frame) (e : 𝓗.E) :
    (heuristic_structure_instance π 𝓗 d₀ d₁ P₀ P).const l (π.index f) e = graded_component_lift_weighted_homogeneous_quotient_lift π d₀ (P₀ l f e) := by
  have h : ∃ f', π.index f' = π.index f := ⟨f, rfl⟩
  have hc : h.choose = f := π.index.injective h.choose_spec
  simp only [heuristic_structure_instance, dif_pos h, hc]

private theorem lin_eval_indexed_frame (l : (heuristic_structure_instance π 𝓗 d₀ d₁ P₀ P).Label) (f : 𝒮.Frame) (e : 𝓗.E)
    (c : 𝒞.θ) :
    (heuristic_structure_instance π 𝓗 d₀ d₁ P₀ P).lin l (π.index f) e c =
      ∑ i ∈ Finset.univ.filter (fun i => π.good_pair_to_element f i = c), graded_component_lift_weighted_homogeneous_quotient_lift π d₁ (P l f e i) := by
  have h : ∃ f', π.index f' = π.index f := ⟨f, rfl⟩
  have hc : h.choose = f := π.index.injective h.choose_spec
  simp only [heuristic_structure_instance, dif_pos h, hc]

private theorem const_eval_nonindexed_zero {φ : 𝒞.Φ} (hφ : ¬∃ f, π.index f = φ)
    (l : (heuristic_structure_instance π 𝓗 d₀ d₁ P₀ P).Label) (e : 𝓗.E) :
    (heuristic_structure_instance π 𝓗 d₀ d₁ P₀ P).const l φ e = 0 := by
  simp only [heuristic_structure_instance, dif_neg hφ]

private theorem lin_eval_nonindexed_zero {φ : 𝒞.Φ} (hφ : ¬∃ f, π.index f = φ)
    (l : (heuristic_structure_instance π 𝓗 d₀ d₁ P₀ P).Label) (e : 𝓗.E) (c : 𝒞.θ) :
    (heuristic_structure_instance π 𝓗 d₀ d₁ P₀ P).lin l φ e c = 0 := by
  simp only [heuristic_structure_instance, dif_neg hφ]

private theorem nonindexed_zero {A : Type} [CommRing A] [Algebra k A] {z : 𝒞.θ ⊕ 𝒞.η → A}
    {φ : 𝒞.Φ} (hφ : ¬∃ f, π.index f = φ) (ξ : 𝒞.θ → A) (l : (heuristic_structure_instance π 𝓗 d₀ d₁ P₀ P).Label)
    (e : 𝓗.E) :
    (heuristic_structure_instance π 𝓗 d₀ d₁ P₀ P).branch_scalar z ξ l φ e = 0 := by
  simp [cone_polynomial_data.labeling_data.branch_scalar, const_eval_nonindexed_zero π hφ, lin_eval_nonindexed_zero π hφ]

variable {A : Type} [CommRing A] [Algebra k A] {z : 𝒞.θ ⊕ 𝒞.η → A}
  (hz : ∀ G ∈ 𝒞.I, aeval z G = 0) (left_kernel_of_one_minus_eps : ∀ G ∈ J, aeval z G = 0)
  (hP₀ : ∀ l f e, P₀ l f e ∈ 𝒮.grade d₀) (hP : ∀ l f e i, P l f e i ∈ 𝒮.grade d₁)

include hP in
private theorem linear_form_sum_additive (l : (heuristic_structure_instance π 𝓗 d₀ d₁ P₀ P).Label) (f : 𝒮.Frame) (e : 𝓗.E)
    (F : 𝒞.θ → A) :
    ∑ c, aeval z ((heuristic_structure_instance π 𝓗 d₀ d₁ P₀ P).lin l (π.index f) e c) * F c =
      ∑ i, nsmul_map_descent π z hz left_kernel_of_one_minus_eps (P l f e i) * F (π.good_pair_to_element f i) := by
  simp only [lin_eval_indexed_frame, map_sum, Finset.sum_mul]
  rw [← Finset.sum_fiberwise Finset.univ (π.good_pair_to_element f)
    fun i => nsmul_map_descent π z hz left_kernel_of_one_minus_eps (P l f e i) * F (π.good_pair_to_element f i)]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.1 hi).2, ← lifted_hom_agrees_with_aeval π hz left_kernel_of_one_minus_eps, graded_lift_maps_back π (hP l f e i)]

include hP₀ hP in
private theorem indexed_frame_decomposition (ξ : 𝒞.θ → A) (l : (heuristic_structure_instance π 𝓗 d₀ d₁ P₀ P).Label) (f : 𝒮.Frame)
    (e : 𝓗.E) :
    (heuristic_structure_instance π 𝓗 d₀ d₁ P₀ P).branch_scalar z ξ l (π.index f) e =
      nsmul_map_descent π z hz left_kernel_of_one_minus_eps (P₀ l f e) + ∑ i, nsmul_map_descent π z hz left_kernel_of_one_minus_eps (P l f e i) * ξ (π.good_pair_to_element f i) := by
  simp only [cone_polynomial_data.labeling_data.branch_scalar]
  rw [linear_form_sum_additive π hz left_kernel_of_one_minus_eps hP, const_eval_indexed_frame, ← lifted_hom_agrees_with_aeval π hz left_kernel_of_one_minus_eps,
    graded_lift_maps_back π (hP₀ l f e)]

end Lift

theorem main_existence_theorem_weighted_homogeneous_quotient_lift {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] {𝒞 : Cone}
    {𝒮 : graded_ring_data k} {𝒜 : extended_polynomial_valuation_conditions 𝒮} {g : ℕ} (𝓗 : cone_polynomial_data 𝒞 g) {root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ}
    {ω : k} {b : ℕ} (π : 𝒞.cone_structure_gaussian_theta_transformations_2 (𝒞.root_ideal_span root ω) 𝒜) (h : g = 𝒮.dim) {ℒ : Type}
    (P₀ : ℒ → 𝒮.Frame → 𝓗.E → 𝒮.Red) (P : ℒ → 𝒮.Frame → 𝓗.E → 𝒮.Coord → 𝒮.Red)
    (hΔ : ∀ α, ∃ n : ℕ, ¬p ∣ n ∧ 𝒞.Δ α = n • 𝓗.U α) (hk : 𝒮.dim_nat = 𝒞.k₁)
    (hcol : all_conditions_conjunction_admissible_structure_main_existence 𝒜 (𝓗.cone_target_map h π.toBase) p b P₀ P) :
    ∃ P' : 𝓗.labeling_data k, weighted_homogeneous_solution_structure 𝓗 root p b ω P' := by
  subst h
  obtain ⟨hW, hC, hX, hF, hR⟩ := hcol
  have hP₀ : ∀ l f e, P₀ l f e ∈ 𝒮.grade (p * (𝒞.k₁ + 1) + b) := fun l f e => by
    rw [← hk]; exact (hW l f e).1
  have hP : ∀ l f e i, P l f e i ∈ 𝒮.grade (p * 𝒞.k₁ + b) := fun l f e i => by
    rw [← hk]; exact (hW l f e).2.1 i
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hn : ∀ α, ∃ n : ℕ, (n : k) ≠ 0 ∧ 𝒞.Δ α = n • 𝓗.U α := fun α => by
    obtain ⟨n, hn, h⟩ := hΔ α
    exact ⟨n, (CharP.cast_eq_zero_iff k p n).not.mpr hn, h⟩
  refine ⟨heuristic_structure_instance π 𝓗 (p * (𝒞.k₁ + 1) + b) (p * 𝒞.k₁ + b) P₀ P, fun l φ e => ?_,
    fun S _ _ x hx bounded_integral_power_and_root => ?_, fun x hx bounded_integral_power_and_root φ E₀ kernel_nonzero ξ => ?_⟩
  · by_cases hφ : ∃ f, π.index f = φ
    · obtain ⟨f, rfl⟩ := hφ
      refine ⟨?_, fun c => ?_⟩
      · rw [const_eval_indexed_frame]; exact graded_lift_weighted_homogeneous π _ _
      · rw [lin_eval_indexed_frame]
        exact IsWeightedHomogeneous.sum _ _ _ fun i _ => graded_lift_weighted_homogeneous π _ _
    · refine ⟨?_, fun c => ?_⟩
      · rw [const_eval_nonindexed_zero π hφ]; exact isWeightedHomogeneous_zero _ _ _
      · rw [lin_eval_nonindexed_zero π hφ]; exact isWeightedHomogeneous_zero _ _ _
  · have hJx := aeval_root_vanishes_on_ideal bounded_integral_power_and_root
    have h_main_bound_3 := lifted_hom_on_reduced_polynomial π hx.1 hJx
    have hcov : 𝒜.locally_factorable (nsmul_map_descent π x hx.1 hJx : 𝒮.Red →+* S) := by
      obtain ⟨α, hα⟩ := hx.2
      obtain ⟨n, hn, h_witness_51⟩ := hn α
      refine π.covers S _ α ?_
      show IsUnit (nsmul_map_descent π x hx.1 hJx (𝒮.red _))
      rw [h_main_bound_3, h_witness_51, map_nsmul, nsmul_eq_mul, ← map_natCast (algebraMap k S)]
      exact ((Ne.isUnit hn).map _).mul hα
    have det_ratio_eq : ∀ f, aeval x (𝒞.W (π.index f)) = nsmul_map_descent π x hx.1 hJx (𝒮.red (𝒮.jacobian f)) :=
      fun f => by rw [π.jacobian_of_up_G_h, h_main_bound_3]
    refine ⟨fun l φ e => ?_, fun δ hδ l φ φ' e => ?_, fun ξ l φ e E₀ => ?_,
      fun v boolean_component_weight a φ E₀ hu off_diagonal_block z_decomposition l => ?_⟩
    · by_cases hφ : ∃ f, π.index f = φ
      · obtain ⟨f, rfl⟩ := hφ
        rw [linear_form_sum_additive π hx.1 hJx hP l f e (fun c => x (.inl c) ^ p)]
        have := congrArg (nsmul_map_descent π x hx.1 hJx) (hW l f e).2.2
        simpa only [map_sum, map_mul, map_pow, map_zero, π.frame_eq, h_main_bound_3, aeval_X] using this
      · simp [lin_eval_nonindexed_zero π hφ]
    · have h_delta_prime_bound : ∀ G, δ (surj_inv_preimage_polynomial π (π.toBase G)) = δ G := fun G =>
        delta_factors_through_to_base π hx.1 hδ (to_base_lift_section π _)
      by_cases hφ' : ∃ f', π.index f' = φ'
      · obtain ⟨f', rfl⟩ := hφ'
        by_cases hφ : ∃ f, π.index f = φ
        · obtain ⟨f, rfl⟩ := hφ
          have main_structural_properties := hX S _ _ hcov (derivation_lift_well_defined π hx.1 hJx hδ) l f f' e
          simp only [RingHom.coe_coe, π.frame_eq, h_delta_prime_bound] at main_structural_properties
          rw [indexed_frame_decomposition π hx.1 hJx hP₀ hP, indexed_frame_decomposition π hx.1 hJx hP₀ hP, det_ratio_eq, det_ratio_eq]
          exact main_structural_properties
        · rw [nonindexed_zero π hφ, non_indexed_weight_vanishes π hx.1 hJx hφ, zero_pow hp0, zero_mul, mul_zero]
      · rw [nonindexed_zero π hφ', non_indexed_weight_vanishes π hx.1 hJx hφ', zero_pow hp0, zero_mul, mul_zero]
    · by_cases hφ : ∃ f, π.index f = φ
      · obtain ⟨f, rfl⟩ := hφ
        have h1 : aeval x (𝓗.D E₀) ^ p * nsmul_map_descent π x hx.1 hJx (P₀ l f e) =
            ∑ j, 𝓗.embed_option_sigma x E₀ e j ^ p * nsmul_map_descent π x hx.1 hJx (P₀ l f (E₀ j)) := by
          have := congrArg (nsmul_map_descent π x hx.1 hJx) (hC l f e E₀).1
          simpa only [map_mul, map_pow, map_sum, cone_polynomial_data.cone_target_map, Fin.cast_refl, Function.comp_id,
            h_main_bound_3, cone_polynomial_data.embed_option_sigma] using this
        have h2 : ∀ i, aeval x (𝓗.D E₀) ^ p * nsmul_map_descent π x hx.1 hJx (P l f e i) =
            ∑ j, 𝓗.embed_option_sigma x E₀ e j ^ p * nsmul_map_descent π x hx.1 hJx (P l f (E₀ j) i) := fun i => by
          have := congrArg (nsmul_map_descent π x hx.1 hJx) ((hC l f e E₀).2 i)
          simpa only [map_mul, map_pow, map_sum, cone_polynomial_data.cone_target_map, Fin.cast_refl, Function.comp_id,
            h_main_bound_3, cone_polynomial_data.embed_option_sigma] using this
        simp only [indexed_frame_decomposition π hx.1 hJx hP₀ hP, mul_add, Finset.sum_add_distrib]
        rw [h1]
        congr 1
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [← mul_assoc]
        rw [← Finset.sum_mul, h2 i]
      · simp [nonindexed_zero π hφ]
    · by_cases hφ : ∃ f, π.index f = φ
      · obtain ⟨f, rfl⟩ := hφ
        have hmul : ∀ a b, base_to_add_hom π v boolean_component_weight (a * b) =
            (nsmul_map_descent π x hx.1 hJx : 𝒮.Red →+* S) (𝒮.red a) * base_to_add_hom π v boolean_component_weight b +
              (nsmul_map_descent π x hx.1 hJx : 𝒮.Red →+* S) (𝒮.red b) * base_to_add_hom π v boolean_component_weight a := by
          intro a b
          obtain ⟨G, rfl⟩ := π.frame_integral_ring_hom_surjective a
          obtain ⟨H, rfl⟩ := π.frame_integral_ring_hom_surjective b
          rw [← map_mul π.toBase G H, base_to_add_hom_apply, base_to_add_hom_apply, base_to_add_hom_apply, formal_deriv_mul_leibniz]
          show _ = nsmul_map_descent π x hx.1 hJx _ * _ + nsmul_map_descent π x hx.1 hJx _ * _
          rw [h_main_bound_3, h_main_bound_3]
        have hunit : IsUnit ((nsmul_map_descent π x hx.1 hJx : 𝒮.Red →+* S) (𝒮.red
            ((𝓗.cone_target_map rfl π.toBase).t a * 𝒮.jacobian f * (𝓗.cone_target_map rfl π.toBase).D E₀))) := by
          simpa only [RingHom.coe_coe, map_mul, cone_polynomial_data.cone_target_map, Fin.cast_refl, Function.comp_id,
            π.jacobian_of_up_G_h, h_main_bound_3, aeval_X, mul_assoc] using hu
        have HF := hF S _ (base_to_add_hom π v boolean_component_weight) hcov hmul a f E₀ hunit off_diagonal_block (fun e' => by
          simpa only [RingHom.coe_coe, cone_polynomial_data.cone_target_map, h_main_bound_3, base_to_add_hom_apply, formal_deriv_variable,
            cone_polynomial_data.swap_properties] using z_decomposition e') l
        simp only [π.frame_eq, base_to_add_hom_apply, formal_deriv_variable, mul_assoc, ← Finset.mul_sum,
          RingHom.coe_coe] at HF
        simp only [mul_assoc, ← Finset.mul_sum]
        refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) HF
        rw [linear_form_sum_additive π hx.1 hJx hP l f e (fun c => v (.inl c) ^ p)]
      · simp [lin_eval_nonindexed_zero π hφ]
  · have hJx := aeval_root_vanishes_on_ideal (bounded_integral_power_and_root.trans (Algebra.algebraMap_self_apply ω).symm)
    have h_main_bound_3 := lifted_hom_on_reduced_polynomial π hx.1 hJx
    by_cases hφ : ∃ f, π.index f = φ
    · obtain ⟨f, rfl⟩ := hφ
      obtain ⟨α, hα⟩ := hx.2
      obtain ⟨n, hn, h_witness_51⟩ := hn α
      have hreg := (π.regular (nsmul_map_descent π x hx.1 hJx) α (by
        rw [h_main_bound_3, h_witness_51, map_nsmul, nsmul_eq_mul]; exact mul_ne_zero hn hα.ne_zero)).1
      have group_local_satisfiability := hR k _ f E₀ (ξ ∘ π.good_pair_to_element f) hreg (by
        simpa only [RingHom.coe_coe, map_mul, π.jacobian_of_up_G_h, h_main_bound_3, cone_polynomial_data.cone_target_map, Fin.cast_refl,
          Function.comp_id] using kernel_nonzero)
      simp only [indexed_frame_decomposition π hx.1 hJx hP₀ hP]
      simp only [RingHom.coe_coe, Function.comp_apply] at group_local_satisfiability
      exact group_local_satisfiability
    · exact (kernel_nonzero (by rw [map_mul, non_indexed_weight_vanishes π hx.1 hJx hφ, zero_mul])).elim

end weighted_homogeneous_quotient_lift

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
