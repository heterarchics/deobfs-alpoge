import Proofs.birational_pullback_chart
import Proofs.symmetric_form_smul
import Proofs.forcing_amm_lemma
import Proofs.quotient_endomorphism

namespace matrix_quadratic_forms

open galois_stabilizer_spec ring_automorphism_lifting.K CategoryTheory AlgebraicGeometry

variable {K : intermediate_field_Q_galois_stabilizer_arithmetic} [NumberField K] {A A' : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {g k : ℕ} {ι : Type}

section
variable [Fintype ι] {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : abelian_variety_data g k C Γ}
  {ψ : ι → V (Fin g) → ℂ} {f : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}

theorem abelian_variety_data.entropy_axioms_full.tor (h : X.entropy_axioms_full ψ f Λ)
    (instance_construction_discriminant_height_main : ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x)) : vanishing_ideal_cone_geometry.complex_analytic_structure e Λ f := by
  obtain ⟨P, hP⟩ := X.symm_implies.lift_equiv_from_images
  refine ⟨h.embeds.1, h.embeds.2, h.embeds.4, h.embeds.3, h.embeds.5, fun z n n₀ m => ?_⟩
  obtain ⟨a, rfl⟩ := P.surjective z
  rw [← map_nsmul, hP, h.mem_iff] at m
  obtain ⟨c, -, hc⟩ := h.value a
  choose y hy using fun i => algebraic_element_in_image_matrix_quadratic_forms e
    (instance_construction_discriminant_height_main i n (16 • a) n₀ (by rw [smul_comm, map_nsmul, m, smul_zero]))
  exact ⟨c, y, hP ▸ hc.trans (congrArg _ (funext fun i => (hy i).symm))⟩

theorem abelian_variety_data.entropy_axioms_full.action_implies_relation (h : X.entropy_axioms_full ψ f Λ) (s : X.invariant_ideal_zeros_condition ψ) {σ : Γ} {n : ℕ} (n₀ : n ≠ 0) {a a' : V (Fin g)}
    (ha : X.map (n • a) = 0) (e : X.action σ (X.map a) = X.map a') : vanishing_ideal_cone_geometry.sigma_equiv_mod_lattice f σ.1 (affine_transform X.Ω a) (affine_transform X.Ω a') := by
  obtain ⟨P, hP⟩ := X.symm_implies.lift_equiv_from_images
  obtain ⟨b, rfl⟩ : ∃ b, n • b = a :=
    ⟨(n : ℝ)⁻¹ • a, by rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀)]⟩
  obtain ⟨b', hb⟩ := X.surjective (X.action σ (X.map b))
  obtain ⟨c, -, hc⟩ := h.value (n • b)
  obtain ⟨c', c₀, hc'⟩ := h.value (n • b')
  obtain ⟨d, hd⟩ := (h.embeds.fibre (affine_transform X.Ω (n • b')) (affine_transform X.Ω a')).2 (by
    rw [← hP, ← map_sub, hP, h.mem_iff, map_sub, ← e, map_nsmul, hb, map_nsmul, map_nsmul, sub_self])
  refine ⟨σ.1 c * c'⁻¹ * d, funext fun i => ?_⟩
  rw [mul_smul, ← hd, hc, hc', smul_smul _ c', inv_mul_cancel_right₀ c₀, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    map_mul, ← mul_smul, ← mul_smul, s.symmetry_of_relation_under_sigma σ i n b b' n₀ (by rwa [sq, mul_smul]) hb.symm, smul_eq_mul]

theorem abelian_variety_data.entropy_axioms_full.torsion_implies_extension (h : X.entropy_axioms_full ψ f Λ) (s : X.invariant_ideal_zeros_condition ψ) (tor : vanishing_ideal_cone_geometry.complex_analytic_structure e Λ f) (σ : Γ) :
    ∃ φ, vanishing_ideal_cone_geometry.ring_aut_compatibility (Λ := Λ) f σ.1 φ := by
  obtain ⟨P, hP⟩ := X.symm_implies.lift_equiv_from_images
  obtain ⟨γ, hγ⟩ := ring_automorphism_lifting.ring_aut_equiv_embeddings e (σ.1.toRingHom.comp e)
  have pre : ∀ (n : ℕ) a', n • P a' ∈ Λ → ∃ a, X.map (n • a) = 0 ∧ X.action σ (X.map a) = X.map a' := fun n a' m => by
    obtain ⟨a, ha⟩ := X.surjective (X.action σ⁻¹ (X.map a'))
    rw [← map_nsmul, hP, h.mem_iff] at m
    exact ⟨a, by rw [map_nsmul, ha, ← map_nsmul, ← map_nsmul, m, map_zero], by
      rw [ha, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]⟩
  refine lattice_reindexing_linear_maps.torsion_character_quotient_representation.quotient_endomorphism_existence tor (fun x => (hγ x).symm) (fun z n n₀ m => ?_) fun w w' n n₀ m m' => ?_
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', ha⟩ := X.surjective (X.action σ (X.map a))
    rw [← map_nsmul, hP, h.mem_iff] at m
    exact ⟨_, hP ▸ h.action_implies_relation s n₀ m ha.symm⟩
  · obtain ⟨a', rfl⟩ := P.surjective w
    obtain ⟨b', rfl⟩ := P.surjective w'
    obtain ⟨a, ha, ha'⟩ := pre n a' m
    obtain ⟨b, hb, hb'⟩ := pre n b' m'
    refine ⟨P a, P b, ?_⟩
    rw [← map_add, ← map_add, hP]
    exact ⟨h.action_implies_relation s n₀ ha ha', h.action_implies_relation s n₀ hb hb', h.action_implies_relation s n₀
      (by rw [smul_add, map_add, ha, hb, add_zero]) (by rw [map_add, map_add, ha', hb', map_add])⟩

end

theorem main_classification [Fintype ι] (frames : motive_exists_character_and_torsion_finiteness) (linear : motive_isomorphism_from_integral_matrix_matrix_quadratic_forms_2) {F : abelian_variety_multiplicative_structure A e g}
    {X : abelian_variety_data g k _ _} (cover : F.is_realizable X) {ψ : ι → V (Fin g) → ℂ} {f Λ} (s : X.invariant_ideal_zeros_condition ψ) (h : X.entropy_axioms_full ψ f Λ)
    (instance_construction_discriminant_height_main : ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x)) :
    ∃ (A' : proper_integral_group_object_galois_stabilizer_arithmetic K) (c : affine_cover_data_matrix_quadratic_forms A'.X ι), isomorphic_divisor_classes A A' ∧
      (∀ y : ι → algebraic_closure_Q_galois_stabilizer_arithmetic, (e ∘ y = fun i => ψ i 0) → c.lifts_to (0 : main_structure_unitary_approximation_setup A').additive_spec_hom_left_component y) ∧
      ∀ y : ι → algebraic_closure_Q_galois_stabilizer_arithmetic, (∃ P : main_structure_unitary_approximation_setup A', c.lifts_to P.additive_spec_hom_left_component y) ↔ y ≠ 0 ∧ ∃ z, ∃ a : ℂ, e ∘ y = a • f z := by
  have tor := h.tor (e := e) instance_construction_discriminant_height_main
  obtain ⟨B, c, u, hu⟩ := tor.existence_with_galois_condition K fun σ hσ =>
    h.torsion_implies_extension s tor ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
  obtain rfl : dim ⟨B.X, B.grp, B.proper, B.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨F'⟩ := ((frames K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ := hu.exp tor (w := F'.exp) ⟨F'.schematization_data_2.1, F'.schematization_data_2.2, F'.schematization_data_2.3, F'.schematization_data_2.4⟩
  obtain ⟨⟨N, N₀, hN⟩, act⟩ := cover
  obtain ⟨P, hP⟩ := X.symm_implies.lift_equiv_from_images
  let L := N.toLinearEquiv' (N.invertibleOfIsUnitDet N₀.isUnit)
  have rep : ∀ z, ∃ a, F.exp z = X.map a ∧ F'.exp (L.symm.trans T.symm.toLinearEquiv z) = u (affine_transform X.Ω a) := fun z => by
    obtain ⟨z, rfl⟩ := L.surjective z
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP]
    exact ⟨a, (hN a).symm, (hT _).trans (congrArg u (by simp))⟩
  have desc : ∀ (y : ι → algebraic_closure_Q_galois_stabilizer_arithmetic) z (a : ℂ), a ≠ 0 → e ∘ y = a • f z →
      ∃ Q : kz_exponential_property.main_structure_unitary_approximation_setup B, c.solution_point_data Q.additive_spec_hom_left_component y ∧ kz_exponential_property.tree_truncation_data.map B e rfl Q = u z := fun y z a a₀ hy => by
    obtain ⟨Q, hQ, hQ'⟩ := vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry.solution_point_data.nsmul_map_descent c (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) e (P := (u z).hom) ((hu.co z).smul.2 ⟨Units.mk0 a a₀, hy⟩)
    exact ⟨Q, hQ, kz_exponential_property.tree_truncation_data.ext hQ'⟩
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, ⟨c.U, c.t, c.normalized_variable_ratio, c.cover, c.one, c.inf, c.mul, c.gen⟩,
    linear.birational_equivalence_from_kernel F F' (L.symm.trans T.symm.toLinearEquiv) (fun z => ?_) fun γ Q Q' z w fin hQ hQ' hw => ?_,
    fun y hy => ?_, fun y => ⟨fun ⟨Q, hQ⟩ => ?_, fun ⟨y₀, z, a, hy⟩ => ?_⟩⟩
  · obtain ⟨a, ha, ha'⟩ := rep z
    rw [ha, ha', ← h.mem_iff]
    exact SetLike.ext_iff.1 hu.ker _
  · obtain ⟨a, ha, ha'⟩ := rep z
    obtain ⟨b, hb, hb'⟩ := rep w
    obtain ⟨σ, hσ⟩ := group_action_lifting.T.exists_place_over_prime e γ.1
    obtain ⟨n, n₀, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 fin
    rw [hb']
    refine (hu.over_morphism_from_ring_hom (g := γ) hσ (hQ'.trans ha') _).2 (h.action_implies_relation s
      (σ := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; rw [hσ, γ.2 x hx]⟩) n₀.ne'
      (by rw [map_nsmul, ← ha, ← hQ, ← map_nsmul, hn, map_zero]) (tree_truncation_data.ext ?_))
    rw [act, ← ha, ← hb, ← hQ, ← hw]
    change spec_map_of_ring_hom_galois_stabilizer_spec (σ : ℂ →+* ℂ) ≫ spec_map_of_ring_hom_galois_stabilizer_spec e ≫ Q.additive_spec_hom_left_component = spec_map_of_ring_hom_galois_stabilizer_spec e ≫ spec_map_of_ring_hom_galois_stabilizer_spec (γ.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic) ≫ Q.additive_spec_hom_left_component
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (spec_map_of_ring_hom_galois_stabilizer_spec · ≫ Q.additive_spec_hom_left_component) (RingHom.ext hσ)
  · obtain ⟨a, a₀, ha⟩ := h.value 0
    rw [← hP, map_zero, smul_zero, ← hy, ← inv_smul_eq_iff₀ a₀] at ha
    obtain ⟨Q, hQ, hQ'⟩ := desc y 0 _ (inv_ne_zero a₀) ha.symm
    obtain rfl : Q = 0 := vanishing_ideal_cone_geometry.map_injective_on_points B e (hQ'.trans ((map_zero u).trans (map_zero _).symm))
    exact hQ
  · obtain ⟨z, hz⟩ := hu.surj (kz_exponential_property.tree_truncation_data.map B e rfl Q)
    obtain ⟨a, ha⟩ := (hz ▸ hu.co z).smul.1 (vanishing_ideal_cone_geometry.affine_cover_data_vanishing_ideal_cone_geometry.solution_point_data.map c e hQ)
    exact ⟨hQ.elim fun j k => Function.ne_iff.2 ⟨j, k.2.1.ne_zero⟩, z, a, ha⟩
  · exact (desc y z a (fun k => y₀ (funext fun i => by simpa [k] using congrFun hy i)) hy).imp fun _ k => k.1

end matrix_quadratic_forms
