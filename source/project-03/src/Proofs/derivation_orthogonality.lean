module
public import Proofs.patched_minor_determinant
public import Proofs.algebra_map_minor_volume

public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data

open valuation_ring_division_transfer char_zero_construction

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : geometric_data_bundle R K g}

private theorem derivation_two_pow_zero {B : Type} [CommRing B] [Algebra B K] (D : Derivation B K K)
    (d : ℤ) : D ((2 : K) ^ d) = 0 := by
  have h : ∀ n : ℕ, D ((2 : K) ^ n) = 0 := fun n => by
    have := D.map_natCast (2 ^ n)
    push_cast at this
    exact this
  rcases d with n | n
  · simpa only [Int.ofNat_eq_coe, zpow_natCast] using h n
  · rw [zpow_negSucc, D.leibniz_inv, h, smul_zero]

private theorem scale_of_pi_component {B : Type} [CommRing B] [Algebra R B] [Algebra B K] [IsScalarTower R B K]
    (π : framed_variety_data F B) (a : Fin g) :
    algebraMap B K (π.action_2 a) ≠ 0 ∧ F.scale (algebraMap B K (π.action_2 a)) =
      2 ^ (if (a : ℕ) = 0 then 0 else F.degree_field + g * F.natural_number_field) *
        algebraMap B K (π.action_2 a) := by
  have hm : algebraMap B K (π.graded_localization.minor π.base) = algebraMap R K (F.minor π.base) := by
    rw [π.as_determinant, ← IsScalarTower.algebraMap_apply]
  unfold framed_variety_data.action_2 first_entry_indicator
  split_ifs with ha
  · simp
  · rw [hm]
    refine ⟨fun h0 => ?_, (trivial_consequence R K g F B π).1 π.base⟩
    have := π.h_minor_is_unit.map (algebraMap B K)
    rw [hm, h0] at this
    exact not_isUnit_zero this

private theorem two_ne_zero_in_K {B : Type} [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] (π : framed_variety_data F B) (hg : 0 < g) (hc : F.natural_number_field = 1) : (2 : K) ≠ 0 := by
  intro h2
  have hm := (trivial_consequence R K g F B π).1 π.base
  rw [h2, zero_pow (by rw [hc]; omega), zero_mul, map_eq_zero] at hm
  have := π.h_minor_is_unit.map (algebraMap B K)
  rw [π.as_determinant, ← IsScalarTower.algebraMap_apply, hm] at this
  exact not_isUnit_zero this

private theorem degree_shift_under_derivation {B T : Type} [CommRing B] [Algebra R B] [Algebra B K]
    [IsScalarTower R B K] [CommRing T] [Algebra B T] (π : framed_variety_data F B) {𝒟 : base_changed_data_type F B T}
    (hs : π.canonical_base_change_spec 𝒟) {Γ : 𝒟.graded_torsor_data} (hΓ : grading_scale_condition Γ) (hg : 0 < g)
    (hc : F.natural_number_field = 1) (a : Fin g) {d : ℤ} {v : normalized_weyl_element B F.coord} (boolean_component_weight : v ∈ Γ.degree d) :
    𝒟.derivation_family a v ∈ Γ.degree (d + cyclic_index_weight F a) := by
  rw [hΓ.2] at boolean_component_weight ⊢
  have hf := hs.2.2.2.2.2.2 a v
  have eval2_homogeneous_scaling_compatible_embedding_lifting := (trivial_consequence R K g F B π).2 π.base a (v : K)
  rw [boolean_component_weight, Derivation.leibniz, derivation_two_pow_zero, smul_zero, add_zero, smul_eq_mul, ← hf, map_mul,
    (scale_of_pi_component π a).2] at eval2_homogeneous_scaling_compatible_embedding_lifting
  have h2 := two_ne_zero_in_K π hg hc
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ h2) (scale_of_pi_component π a).1)
  rw [eval2_homogeneous_scaling_compatible_embedding_lifting]
  simp only [← zpow_natCast]
  have exp_nilpotent_intertiner : (2 : K) ^ ((F.degree_field + (g - 1) * F.natural_number_field : ℕ) : ℤ) * 2 ^ d =
      2 ^ (((if (a : ℕ) = 0 then 0 else F.degree_field + g * F.natural_number_field : ℕ)) : ℤ) *
        2 ^ (d + cyclic_index_weight F a) := by
    rw [← zpow_add₀ h2, ← zpow_add₀ h2]
    congr 1
    unfold cyclic_index_weight
    split_ifs <;> push_cast [Nat.cast_sub (show 1 ≤ g from hg)] <;> ring
  linear_combination (algebraMap B K (π.action_2 a) * ((𝒟.derivation_family a v : normalized_weyl_element B F.coord) : K)) * exp_nilpotent_intertiner

private theorem ring_hom_preserves_orthogonality {S V : Type} [CommRing S] [CommRing V] (f : S →+* V) {m : ℕ}
    (u w : Fin m → S) (p : Prop) [Decidable p] (hw : ∑ i, u i * w i = if p then 1 else 0) :
    ∑ i, f (u i) * f (w i) = if p then 1 else 0 := by
  have := congrArg f hw
  rw [map_sum] at this
  simp only [map_mul] at this
  rw [this]
  split_ifs <;> simp

private theorem algebra_map_from_dual_basis {T V : Type} [CommRing T] [CommRing V] [Algebra T V] {n m : ℕ}
    (C : Fin n → T) (y : Fin n → Fin m → V) (x : Fin m → V) (a b : Fin n)
    (hd : ∀ a', ∑ i, x i * y a' i = if a = a' then 1 else 0)
    (hk : ∀ i, y b i = ∑ a', C a' • y a' i) : algebraMap T V (C a) = if a = b then 1 else 0 := by
  have h1 := hd b
  simp only [hk, Finset.mul_sum, mul_smul_comm] at h1
  rw [Finset.sum_comm] at h1
  simp only [← Finset.smul_sum, hd, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true] at h1
  rw [Algebra.smul_def, mul_one] at h1
  exact h1

variable {k : Type} [Field k] {ρ : F.extension_data_valuation_ring_integral_closure k} {h : R}

set_option maxHeartbeats 1000000 in
private theorem matrix_times_t_pow_orthogonality (P : patched_algebra_data ρ h (FractionRing ρ.Red)) (Γ : P.to_lifted_data.polynomial_dual_number_geometry.graded_torsor_data)
    (hΓ : letI := P.algebra; grading_scale_condition (𝒟 := P.polynomial_dual_number_geometry) Γ) (hg : 0 < g)
    (hc : F.natural_number_field = 1) (t : kˣ) (φ : P.to_lifted_data.grading_automorphism Γ t) (b a : Fin g) :
    φ.matrix b a * algebraMap k (FractionRing ρ.Red) ((t : k) ^ cyclic_index_weight F a) =
      if a = b then 1 else 0 := by
  have ht : (t : k) ≠ 0 := t.ne_zero
  have key : ∀ v, P.to_lifted_data.polynomial_dual_number_geometry.red (P.to_lifted_data.polynomial_dual_number_geometry.derivation_family b v) =
      ∑ a, (φ.matrix b a * algebraMap k (FractionRing ρ.Red) ((t : k) ^ cyclic_index_weight F a)) •
        P.to_lifted_data.polynomial_dual_number_geometry.red (P.to_lifted_data.polynomial_dual_number_geometry.derivation_family a v) := by
    intro v
    have boolean_component_weight : v ∈ AddSubgroup.closure (⋃ d, Γ.degree d) := by rw [Γ.degrees_span]; trivial
    induction boolean_component_weight using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨d, hx⟩ := Set.mem_iUnion.1 hx
      have e1 := φ.field_action_eq b (P.to_lifted_data.polynomial_dual_number_geometry.red x)
      have hfr : ∀ a, P.to_lifted_data.polynomial_dual_number_geometry.field a (P.to_lifted_data.polynomial_dual_number_geometry.red x) =
          P.to_lifted_data.polynomial_dual_number_geometry.red (P.to_lifted_data.polynomial_dual_number_geometry.derivation_family a x) := fun a => P.to_lifted_data.polynomial_dual_number_geometry.field_red_commutes a x
      rw [φ.h_degree_bound_43 d x hx, Derivation.map_smul] at e1
      erw [hfr] at e1
      have e2 : ∀ a ∈ Finset.univ, φ.matrix b a • φ.onFun (P.to_lifted_data.polynomial_dual_number_geometry.field a (P.to_lifted_data.polynomial_dual_number_geometry.red x)) =
          φ.matrix b a • (algebraMap k (FractionRing ρ.Red) ((t : k) ^ (d + cyclic_index_weight F a)) •
            P.to_lifted_data.polynomial_dual_number_geometry.red (P.to_lifted_data.polynomial_dual_number_geometry.derivation_family a x)) := fun a _ => by
        rw [hfr, φ.h_degree_bound_43 _ _ (by
          letI := P.algebra
          exact degree_shift_under_derivation P.patch P.standard hΓ hg hc a hx)]
      erw [Finset.sum_congr rfl e2] at e1
      have algebra_map_eq_5 : algebraMap k (FractionRing ρ.Red) ((t : k) ^ (-d)) *
          algebraMap k (FractionRing ρ.Red) ((t : k) ^ d) = 1 := by
        rw [← map_mul, ← zpow_add₀ ht, neg_add_cancel, zpow_zero, map_one]
      calc _ = algebraMap k (FractionRing ρ.Red) ((t : k) ^ (-d)) •
            (algebraMap k (FractionRing ρ.Red) ((t : k) ^ d) •
              P.to_lifted_data.polynomial_dual_number_geometry.red (P.to_lifted_data.polynomial_dual_number_geometry.derivation_family b x)) := by
            rw [smul_smul, algebra_map_eq_5, one_smul]
        _ = _ := by
            rw [e1, Finset.smul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [smul_smul, smul_smul, zpow_add₀ ht, map_mul]
            congr 1
            linear_combination (φ.matrix b a *
              algebraMap k (FractionRing ρ.Red) ((t : k) ^ cyclic_index_weight F a)) * algebra_map_eq_5
    | zero => simp
    | add x y _ _ hx hy =>
      have ha : ∀ a : Fin g, P.to_lifted_data.polynomial_dual_number_geometry.red (P.to_lifted_data.polynomial_dual_number_geometry.derivation_family a (x + y)) =
          P.to_lifted_data.polynomial_dual_number_geometry.red (P.to_lifted_data.polynomial_dual_number_geometry.derivation_family a x) + P.to_lifted_data.polynomial_dual_number_geometry.red (P.to_lifted_data.polynomial_dual_number_geometry.derivation_family a y) :=
        fun a => by
          rw [Derivation.map_add]
          exact P.to_lifted_data.polynomial_dual_number_geometry.red.map_add _ _
      simp only [ha]
      rw [hx, hy, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [← smul_add]; exact congrArg _ (ha a).symm
    | neg x _ hx =>
      rw [Derivation.map_neg, P.to_lifted_data.polynomial_dual_number_geometry.red.map_neg, hx, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ => by
        rw [← smul_neg]
        exact congrArg _ (by rw [Derivation.map_neg]; exact (P.to_lifted_data.polynomial_dual_number_geometry.red.map_neg _).symm)
  obtain ⟨m, u, w, -, hw⟩ := P.to_lifted_data.polynomial_dual_number_geometry.dual P.to_lifted_data.polynomial_dual_number_geometry.origin a
  have h_main_bound_3 : ∀ a' : Fin g, ∑ i, P.to_lifted_data.polynomial_dual_number_geometry.red (u i) * P.to_lifted_data.polynomial_dual_number_geometry.red (P.to_lifted_data.polynomial_dual_number_geometry.derivation_family a' (w i)) =
      if a = a' then 1 else 0 := fun a' =>
    ring_hom_preserves_orthogonality P.to_lifted_data.polynomial_dual_number_geometry.red u _ _ (hw a')
  apply P.to_lifted_data.polynomial_dual_number_geometry.injective
  refine (algebra_map_from_dual_basis (fun a' => φ.matrix b a' *
    algebraMap k (FractionRing ρ.Red) ((t : k) ^ cyclic_index_weight F a'))
    (fun a' i => P.to_lifted_data.polynomial_dual_number_geometry.red (P.to_lifted_data.polynomial_dual_number_geometry.derivation_family a' (w i))) (fun i => P.to_lifted_data.polynomial_dual_number_geometry.red (u i))
    a b h_main_bound_3 fun i => key (w i)).trans ?_
  by_cases hab : a = b
  · rw [if_pos hab]
    exact (if_pos hab).trans (algebraMap (FractionRing ρ.Red) P.to_lifted_data.Total).map_one.symm
  · rw [if_neg hab]
    exact (if_neg hab).trans (algebraMap (FractionRing ρ.Red) P.to_lifted_data.Total).map_zero.symm

private theorem phi_on_base_element (P : patched_algebra_data ρ h (FractionRing ρ.Red))
    {Γ : P.to_lifted_data.polynomial_dual_number_geometry.graded_torsor_data} {t : kˣ} (φ : P.to_lifted_data.grading_automorphism Γ t) {n : ℕ} {r : R}
    (hr : F.scale (algebraMap R K r) = 2 ^ n * algebraMap R K r) :
    φ.map_coeff_addHom (P.to_lifted_data.polynomial_dual_number_geometry.base (algebraMap R (adjoin_inverse_eval K h) r)) =
      algebraMap k (FractionRing ρ.Red) ((t : k) ^ n) * P.to_lifted_data.polynomial_dual_number_geometry.base (algebraMap R (adjoin_inverse_eval K h) r) := by
  letI := P.algebra
  have hb : P.to_lifted_data.polynomial_dual_number_geometry.base (algebraMap R (adjoin_inverse_eval K h) r) =
      algebraMap ρ.Red (FractionRing ρ.Red) (ρ.red r) := by
    change P.polynomial_dual_number_geometry.base _ = _
    rw [P.standard.1]
    exact P.algebraMap_eq r
  rw [hb]
  have co_intertwining := φ.coord_map (ρ.red r)
  rw [φ.h_grade_action n _ (ρ.red_in_teichmuller_prod n r hr)] at co_intertwining
  first
  | rw [Algebra.smul_def, map_mul, AlgHom.commutes] at co_intertwining
  | erw [AlgHom.map_smul_of_tower, Algebra.smul_def] at co_intertwining
  | erw [map_smul, Algebra.smul_def] at co_intertwining
  exact co_intertwining

private theorem phi_on_patch_element {E : Type} (ι : E → F.base_type_2)
    (P : patched_algebra_data ρ h (FractionRing ρ.Red)) {Γ : P.to_lifted_data.polynomial_dual_number_geometry.graded_torsor_data} {t : kˣ}
    (φ : P.to_lifted_data.grading_automorphism Γ t) (e : E) (a : Fin g) :
    φ.map_coeff_addHom (P.to_lifted_data.polynomial_dual_number_geometry.base (patched_minor_value P.patch ι e a)) =
      algebraMap k (FractionRing ρ.Red)
        ((t : k) ^ (if (a : ℕ) = 0 then F.degree_field + g * F.natural_number_field else 0)) *
        P.to_lifted_data.polynomial_dual_number_geometry.base (patched_minor_value P.patch ι e a) := by
  have hM := phi_on_base_element P φ
    ((trivial_consequence R K g F (adjoin_inverse_eval K h) P.patch).1 (Function.update P.patch.base a (ι e)))
  unfold patched_minor_value framed_variety_data.action_2 first_entry_indicator
  split_ifs with ha
  · rw [Ring.inverse_one, mul_one]
    exact hM
  · have hu := P.patch.h_minor_is_unit
    rw [P.patch.as_determinant] at hu ⊢
    have hW := phi_on_base_element P φ ((trivial_consequence R K g F (adjoin_inverse_eval K h) P.patch).1 P.patch.base)
    have hXY : P.to_lifted_data.polynomial_dual_number_geometry.base (Ring.inverse (algebraMap R (adjoin_inverse_eval K h) (F.minor P.patch.base))) *
        P.to_lifted_data.polynomial_dual_number_geometry.base (algebraMap R (adjoin_inverse_eval K h) (F.minor P.patch.base)) = 1 := by
      rw [← RingHom.map_mul, Ring.inverse_mul_cancel _ hu, RingHom.map_one]
    have hst : algebraMap k (FractionRing ρ.Red) ((t : k) ^ (F.degree_field + g * F.natural_number_field)) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap k (FractionRing ρ.Red)).injective]
      exact pow_ne_zero _ t.ne_zero
    have hY : P.to_lifted_data.polynomial_dual_number_geometry.base (algebraMap R (adjoin_inverse_eval K h) (F.minor P.patch.base)) ≠ 0 :=
      right_ne_zero_of_mul_eq_one hXY
    have h_coeff_map_eq := congrArg φ.map_coeff_addHom hXY
    rw [RingHom.map_mul, RingHom.map_one, hW] at h_coeff_map_eq
    rw [RingHom.map_mul, RingHom.map_mul, hM, eq_inv_of_mul_eq_one_left h_coeff_map_eq, eq_inv_of_mul_eq_one_left hXY,
      pow_zero, RingHom.map_one, one_mul]
    field_simp

public theorem patch_eigenvector_main_theorem : patch_eigenvector_property := by
  intro R K E _ _ _ g F ι k _ ρ h P Γ hΓ hc t φ e
  refine funext fun (i : Fin g) => ?_
  have hg : 0 < g := i.pos
  have hinv : ∀ a : Fin g, φ.matrix i a = (if a = i then 1 else 0) *
      algebraMap k (FractionRing ρ.Red) ((t : k) ^ (-cyclic_index_weight F a)) := fun a => by
    rw [← matrix_times_t_pow_orthogonality P Γ hΓ hg hc t φ i a, mul_assoc, ← RingHom.map_mul, ← zpow_add₀ t.ne_zero,
      add_neg_cancel, zpow_zero, RingHom.map_one, mul_one]
  have hex : -cyclic_index_weight F i +
      (((if (i : ℕ) = 0 then F.degree_field + g * F.natural_number_field else 0 : ℕ)) : ℤ) = 1 := by
    unfold cyclic_index_weight
    rw [hc]
    split_ifs <;> push_cast <;> ring
  show ∑ a : Fin g, φ.matrix i a * φ.map_coeff_addHom (P.to_lifted_data.polynomial_dual_number_geometry.base (patched_minor_value P.patch ι e a)) = _
  rw [Finset.sum_eq_single i (fun a _ ha => by rw [hinv a, if_neg ha, zero_mul, zero_mul])
    (fun hi => absurd (Finset.mem_univ i) hi)]
  rw [hinv i, if_pos rfl, one_mul, phi_on_patch_element ι P φ e i, ← mul_assoc, ← RingHom.map_mul,
    ← zpow_natCast, ← zpow_add₀ t.ne_zero, hex, zpow_one, Algebra.smul_def]

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
