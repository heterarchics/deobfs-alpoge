module
public import Proofs.diagram_isomorphism_measure

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer

open bounded_height_framework.graded_localization_algebra TensorProduct descent_data_frobenius_lifting

private theorem adjoin_ring_hom_mem_subalgebra {A S A' S' : Type} [CommRing A] [CommRing S] [Algebra A S]
    [CommRing A'] [CommRing S'] [Algebra A' S'] (f : S →+* S') {s : Set S}
    {t : Subalgebra A' S'} (hA : ∀ a, f (algebraMap A S a) ∈ t) (hs : ∀ x ∈ s, f x ∈ t) {x : S}
    (hx : x ∈ Algebra.adjoin A s) : f x ∈ t := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap a => exact hA a
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

section Inclusion

variable {B B' K ι : Type} [CommRing B] [CommRing B'] [Field K] [Algebra B K] [Algebra B' K]
  {β : B →+* B'}

private theorem adjoin_subset_of_algebra_map_compat (hβ : ∀ b, algebraMap B' K (β b) = algebraMap B K b)
    (s : Set K) {x : K} (hx : x ∈ Algebra.adjoin B s) : x ∈ Algebra.adjoin B' s :=
  adjoin_ring_hom_mem_subalgebra (RingHom.id K) (fun b => hβ b ▸ algebraMap_mem _ (β b))
    (fun _ h => Algebra.subset_adjoin h) hx

private def poly_eval_ring_hom (y : ι → K) (hβ : ∀ b, algebraMap B' K (β b) = algebraMap B K b) :
    normalized_weyl_element B y →+* normalized_weyl_element B' y :=
  RingHom.codRestrict (normalized_weyl_element B y).val.toRingHom (normalized_weyl_element B' y) fun v => adjoin_subset_of_algebra_map_compat hβ _ v.2

private theorem poly_eval_ring_hom_on_algebra_map (y : ι → K)
    (hβ : ∀ b, algebraMap B' K (β b) = algebraMap B K b) (b : B) :
    poly_eval_ring_hom y hβ (algebraMap B (normalized_weyl_element B y) b) = algebraMap B' (normalized_weyl_element B' y) (β b) :=
  Subtype.ext (hβ b).symm

end Inclusion

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : geometric_data_bundle R K g}
  {B T : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]

omit [Algebra R B] in
private theorem field_commutes_with_tensor {𝒟 : base_changed_data_type F B T} (h_main_bound_3 : ∀ v, 𝒟.red v = (1 : T) ⊗ₜ[B] v)
    (a : Fin g) (t : T) (v : normalized_weyl_element B F.coord) : 𝒟.field a (t ⊗ₜ v) = t ⊗ₜ 𝒟.derivation_family a v := by
  have h := 𝒟.field_red_commutes a v
  rw [h_main_bound_3, h_main_bound_3] at h
  rw [← mul_one t, ← smul_eq_mul, ← smul_tmul', Derivation.map_smul, h, smul_tmul', smul_eq_mul]

private theorem pi_component_is_unit (π : framed_variety_data F B) (i : Fin g) : IsUnit (π.action_2 i) := by
  unfold framed_variety_data.action_2 first_entry_indicator
  split_ifs
  exacts [isUnit_one, π.h_minor_is_unit]

private theorem field_independent_of_base {B' : Type} [CommRing B'] [Algebra R B'] [Algebra B' K] (π : framed_variety_data F B)
    (π' : framed_variety_data F B') (E : Fin g → F.base_type_2) (i : Fin g) (f : K) :
    π'.graded_localization.field E i f = π.graded_localization.field E i f := by
  simp_rw [structure_data_graded_localization_algebra.field_as_updated_determinant, π.discriminant_eq_2, π'.discriminant_eq_2, π.field_eq, π'.field_eq,
    π.deriv_eq, π'.deriv_eq]

theorem conjunction_of_three_hypotheses_implies_main_result : main_conjunction_prop_valuation_ring_division_transfer := by
  intro hI hL hC R K _ _ _ g F B T _ _ _ _ _ π B' T' _ _ _ _ _ π' 𝒟 h_base_changed_data β j hβ hj hs hs'
  obtain ⟨-, h_main_bound_3, hlc, hch, degree_bound_eq_2, -, subfield_membership_2⟩ := hs
  obtain ⟨-, h_map_degree, hs_snd, h_second_component_5, h_extra_58, -, h_remaining_24⟩ := hs'
  set incl := poly_eval_ring_hom F.coord (β := (β : B →+* B')) hβ
  obtain ⟨ψ, hψ⟩ := hL B T (normalized_weyl_element B F.coord) (T' ⊗[B'] normalized_weyl_element B' F.coord)
    ((algebraMap T' _).comp j) (Algebra.TensorProduct.includeRight.toRingHom.comp incl)
    fun b => by
      simp only [RingHom.comp_apply, hj, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Algebra.TensorProduct.includeRight_apply, incl,
        Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
      rw [Algebra.algebraMap_eq_smul_one (A := T'), smul_tmul, ← Algebra.algebraMap_eq_smul_one]
      exact congrArg _ (poly_eval_ring_hom_on_algebra_map F.coord hβ b).symm
  have hψ' : ∀ t v, ψ (t ⊗ₜ v) = j t ⊗ₜ incl v := fun t v => by
    rw [hψ]
    simp [Algebra.TensorProduct.algebraMap_apply]
  have hypothesis_name : ∀ a, Units.map ψ.toMonoidHom (base_change_pole_unit F B T a) = base_change_pole_unit F B' T' a :=
    fun a => Units.ext <| (hψ' 1 _).trans (by rw [map_one]; rfl)
  have halg : ∀ r, ψ (algebraMap T _ r) = algebraMap T' _ (j r) := fun r => by
    simpa [Algebra.TensorProduct.algebraMap_apply] using hψ' r 1
  have hU : ∀ b, IsUnit (π'.action_2 b * (β : B →+* B') (π.graded_localization.minor π.base)) :=
    fun b => (pi_component_is_unit π' b).mul (π.h_minor_is_unit.map _)
  obtain ⟨m, hm⟩ : ∃ m : Fin g → Fin g → B', ∀ b i, m b i =
      Ring.inverse (π'.action_2 b * (β : B →+* B') (π.graded_localization.minor π.base)) *
        (β : B →+* B') (π.iterate_residue π'.base b i) := ⟨_, fun _ _ => rfl⟩
  have h_deg : ∀ b a, algebraMap B' K (π'.action_2 b * (β : B →+* B') (π.graded_localization.minor π.base)) *
      algebraMap B' K (m b a) = algebraMap B K (π.iterate_residue π'.base b a) := fun b a => by
    rw [← map_mul, hm, ← mul_assoc, Ring.mul_inverse_cancel _ (hU b), one_mul,
      AlgHom.coe_toRingHom, hβ]
  have v_le_bound_expr : ∀ b v, h_base_changed_data.derivation_family b (incl v) = ∑ a, m b a • incl (𝒟.derivation_family a v) := by
    intro b v
    apply Subtype.ext
    apply mul_left_cancel₀ ((hU b).map (algebraMap B' K)).ne_zero
    have hsum : algebraMap B' K (π'.action_2 b * (β : B →+* B') (π.graded_localization.minor π.base)) *
        ((∑ a, m b a • incl (𝒟.derivation_family a v) : normalized_weyl_element B' F.coord) : K) =
          ∑ a, algebraMap B K (π.graded_localization.minor (Function.update π'.base b (π.base a))) *
            π.graded_localization.field π.base a v := by
      rw [AddSubmonoidClass.coe_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Subalgebra.coe_smul, Algebra.smul_def, ← mul_assoc, h_deg, framed_variety_data.iterate_residue, map_mul,
        mul_assoc, ← subfield_membership_2 a v]
      rfl
    rw [hsum, ← (hI B K _ _ g F.coord π.graded_localization π.injective).1 π.base π'.base b v, map_mul,
      mul_comm (algebraMap B' K _), mul_assoc, h_remaining_24, AlgHom.coe_toRingHom, hβ, field_independent_of_base π π']
    rfl
  refine ⟨{
      map_coeff_addHom := j
      onFun := ψ
      matrix := fun b i => algebraMap B' T' (m b i)
      map_alg_hom_2 := halg
      maps_tpp := fun c z hz => ?_
      pole_map_eq := fun c => ?_
      field_action_eq := fun b z => ?_
      onBase := β
      ring_hom_3 := incl
      h_base_compat := poly_eval_ring_hom_on_algebra_map F.coord hβ
      red_preserved := fun v => by rw [h_main_bound_3, h_map_degree, hψ', map_one]
      jacobian_hom_mem := fun c v boolean_component_weight => ?_ }, rfl, rfl, fun _ => rfl, hψ', fun b i => ?_⟩
  · rw [hch] at hz
    rw [h_second_component_5]
    refine adjoin_ring_hom_mem_subalgebra ψ (fun r => halg r ▸ algebraMap_mem _ _) ?_ hz
    rintro _ ⟨a, rfl⟩
    refine Algebra.subset_adjoin ⟨a, ?_⟩
    beta_reduce
    rw [← hypothesis_name a, ← hypothesis_name c, ← map_inv, ← map_mul]
    rfl
  · rw [degree_bound_eq_2, h_extra_58, ← hypothesis_name c, ← map_inv]
    rfl
  · induction z with
    | tmul t v =>
      rw [hψ', field_commutes_with_tensor h_map_degree, v_le_bound_expr, tmul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [field_commutes_with_tensor h_main_bound_3, hψ', smul_tmul', smul_eq_mul, ← Algebra.smul_def, smul_tmul]
    | add x y hx hy => simp only [map_add, hx, hy, smul_add, Finset.sum_add_distrib]
  · rw [hlc] at boolean_component_weight
    rw [hs_snd]
    exact ((hC B' K _ F.coord F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin).1 c _).2
      (adjoin_subset_of_algebra_map_compat hβ _ (((hC B K _ F.coord F.nonzero_determinant_implies_nonzero_entry_matrix_determinant_and_linear_system F.origin).1 c v).1 boolean_component_weight))
  · dsimp only
    rw [← map_mul, hm, ← mul_assoc, Ring.mul_inverse_cancel _ (hU b), one_mul]

end bounded_height_framework.gaussian_theta_transformations.valuation_ring_division_transfer
