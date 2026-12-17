import Proofs.lattice_galois_extension
import Proofs.block_diag_matrix_rank
import Proofs.valuation_meet_transfer

section

open scoped NNReal ENNReal BigOperators Kronecker
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module height_bound_monomial_system

section Stable
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽}
  {M : finite_strict_complete_distance.{0} ℚ} {N : finite_strict_complete_distance.{0} 𝔽}

private theorem left_mul_matrix_identity {ι : Type} [DecidableEq ι] (a : 𝔽) :
    left_mul_matrix_block_algebraic_number_theory_minkowski_3 b (a • (1 : Matrix ι ι 𝔽)) = (1 : Matrix ι ι ℚ) ⊗ₖ Algebra.leftMulMatrix b a := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  by_cases h : k = i
  · subst h
    simp [left_mul_matrix_block_algebraic_number_theory_minkowski_3]
  · simp [left_mul_matrix_block_algebraic_number_theory_minkowski_3, h]

private theorem index_map_commutes_with {ι κ : Type} (f : κ → ι) :
    left_mul_matrix_block_algebraic_number_theory_minkowski_3 b (if_then_pick 𝔽 f) = if_then_pick ℚ fun p : κ × n => (f p.1, p.2) := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  by_cases h : i = f k
  · subst h
    by_cases h' : l' = l
    · subst h'
      simp [left_mul_matrix_block_algebraic_number_theory_minkowski_3, if_then_pick]
    · simp [left_mul_matrix_block_algebraic_number_theory_minkowski_3, if_then_pick, h', Matrix.one_apply_ne (Ne.symm h')]
  · simp [left_mul_matrix_block_algebraic_number_theory_minkowski_3, if_then_pick, h]

private theorem sub_module_map_le_self {ι : Type} [Fintype ι] [DecidableEq ι] (U : M.Sub ι) (a : 𝔽) :
    (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun _ : n => U).map (left_mul_matrix_block_algebraic_number_theory_minkowski_3 b (a • (1 : Matrix ι ι 𝔽))) ≤ matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun _ :
        n => U := by
  rw [left_mul_matrix_identity]
  exact galois_correspondence_rank.tensor_kronecker_map_le _ U

omit [Algebra ℚ 𝔽] in
private theorem scalar_map_le_self {ι : Type} [Fintype ι] [DecidableEq ι] (S : N.Sub ι) (a : 𝔽) :
    S.map (a • (1 : Matrix ι ι 𝔽)) ≤ S := by
  rintro _ ⟨x, hx, rfl⟩
  rw [matrix_toLin_smul_apply, mulVec_one_x]
  exact S.1.smul_mem a hx

omit [DecidableEq n] in
private theorem fintype_card_nonzero [Nonempty n] : (Fintype.card n : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.2 Fintype.card_ne_zero

namespace bounded_lattice_extension_data
variable (st : bounded_lattice_extension_data b M N) [Nonempty n]

omit [Nonempty n] in
private theorem e_map_scalar_matrix_le {ι : Type} [Fintype ι] [DecidableEq ι] (S : N.Sub ι) (a : 𝔽) :
    (st.e ι S).map (left_mul_matrix_block_algebraic_number_theory_minkowski_3 b (a • (1 : Matrix ι ι 𝔽))) ≤ st.e ι S := by
  rw [← st.map]
  exact OrderHomClass.mono _ (scalar_map_le_self S a)

include st in
private theorem e_le_iff_sub_le {ι : Type} [Fintype ι] {S T : N.Sub ι} : st.e ι S ≤ st.e ι T ↔ S ≤ T := by
  refine ⟨fun h => ?_, fun h => OrderHomClass.mono _ h⟩
  have l : finite_strict_complete_distance.log_cubed_bound (S ⊓ T) = finite_strict_complete_distance.log_cubed_bound S := by
    have e := congrArg finite_strict_complete_distance.log_cubed_bound (show st.e ι (S ⊓ T) = st.e ι S by rw [map_inf, inf_eq_left.2 h])
    rw [st.log_cubed_bound, st.log_cubed_bound] at e
    exact mul_left_cancel₀ (fintype_card_nonzero (n := n)) e
  rcases (inf_le_left : S ⊓ T ≤ S).lt_or_eq with lt | eq
  · exact absurd l (finite_strict_complete_distance.val_strictMono_x lt).ne
  · exact inf_eq_left.1 eq

private theorem e_injective {ι : Type} [Fintype ι] : Function.Injective (st.e ι) := fun _ _ h =>
  le_antisymm (st.e_le_iff_sub_le.1 h.le) (st.e_le_iff_sub_le.1 h.ge)

open Classical in
private def lift {ι : Type} [Fintype ι] (S : M.Sub (ι × n)) : N.Sub ι :=
  if h : ∃ T, st.e ι T = S then h.choose else ⊥

omit [Nonempty n] in
private theorem lift_spec_x {ι : Type} [Fintype ι] {S : M.Sub (ι × n)} (h : ∃ T, st.e ι T = S) :
    st.e ι (st.lift S) = S := by
  simp only [lift, h, ↓reduceDIte]
  exact h.choose_spec

omit [Nonempty n] in
private theorem exists_spanning_set_for_submodule {ι : Type} [Fintype ι] (U : M.Sub ι) : ∃ T, st.e ι T = matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun _ :
    n => U := by
  classical exact st.surjective_cover _ (sub_module_map_le_self U)

omit [Nonempty n] in
private theorem ultraproduct_hom_extension (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M.tomatroid_structure_entropy_decomposition_determinant_2) {ι : Type} [Fintype ι] (S : N.Sub ι) :
    ∃ T, st.e ι T = φ.app _ (st.e ι S) := by
  classical
  refine st.surjective_cover _ fun a => ?_
  rw [← φ.graded_component_homomorphism_compat]
  exact φ.mono (st.e_map_scalar_matrix_le S a)

private def e_inv_mono (ι : Type) [Fintype ι] : M.Sub ι →o N.Sub ι where
  toFun U := st.lift (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun _ : n => U)
  monotone' U V h := st.e_le_iff_sub_le.1 (by
    rw [st.lift_spec_x (st.exists_spanning_set_for_submodule U), st.lift_spec_x (st.exists_spanning_set_for_submodule V)]
    exact matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_iinf_mono fun _ => h)

private theorem e_inv_mono_spec {ι : Type} [Fintype ι] (U : M.Sub ι) :
    st.e ι (st.e_inv_mono ι U) = matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun _ : n => U :=
  st.lift_spec_x (st.exists_spanning_set_for_submodule U)

private def hom_lift_x (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M.tomatroid_structure_entropy_decomposition_determinant_2) (ι : Type) [Fintype ι] (S : N.Sub ι) : N.Sub ι :=
  st.lift (φ.app _ (st.e ι S))

omit [Nonempty n] in
private theorem hom_lift_spec (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M.tomatroid_structure_entropy_decomposition_determinant_2) {ι : Type} [Fintype ι] (S : N.Sub ι) :
    st.e ι (st.hom_lift_x φ ι S) = φ.app _ (st.e ι S) :=
  st.lift_spec_x (st.ultraproduct_hom_extension φ S)

private def induced_hom (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M.tomatroid_structure_entropy_decomposition_determinant_2) : N.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2 where
  app ι _ :=
    { toFun := st.hom_lift_x φ ι
      map_sup' := fun S T => st.e_injective (by simp only [map_sup, hom_lift_spec])
      map_inf' := fun S T => st.e_injective (by simp only [map_inf, hom_lift_spec])
      map_top' := st.e_injective (by simp only [map_top, hom_lift_spec])
      map_bot' := st.e_injective (by simp only [map_bot, hom_lift_spec]) }
  graded_component_homomorphism_compat t S := st.e_injective (by
    show st.e _ (st.hom_lift_x φ _ (S.map t)) = st.e _ ((st.hom_lift_x φ _ S).map t)
    simp only [st.map, hom_lift_spec, φ.graded_component_homomorphism_compat])
  reindex_t_app t S := st.e_injective (by
    show st.e _ (st.hom_lift_x φ _ (S.reindex_T t)) = st.e _ ((st.hom_lift_x φ _ S).reindex_T t)
    simp only [st.comap, hom_lift_spec, φ.reindex_t_app])

private theorem induced_hom_spec (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom M.tomatroid_structure_entropy_decomposition_determinant_2) {ι : Type} [Fintype ι] (S : N.Sub ι) :
    st.e ι ((st.induced_hom φ).app ι S) = φ.app _ (st.e ι S) :=
  st.hom_lift_spec φ S

private def lift_group_action_to_module {G : Type} [Group G] (a : matroid_structure_entropy_decomposition_determinant_2.group_action_on_matroid G M.tomatroid_structure_entropy_decomposition_determinant_2)
    (hlg : ∀ g ι [Fintype ι] (S : M.Sub ι), finite_strict_complete_distance.log_cubed_bound ((a.hom g).app ι S) = finite_strict_complete_distance.log_cubed_bound S) :
        finite_strict_complete_distance.group_action_on_matroid G N where
  hom g := st.induced_hom (a.hom g)
  one ι _ S := st.e_injective (by rw [induced_hom_spec, a.one])
  mul g h ι _ S := st.e_injective (by simp only [induced_hom_spec, a.mul])
  log_cubed_bound g ι _ S := mul_left_cancel₀ (fintype_card_nonzero (n := n))
      (by rw [← st.log_cubed_bound, ← st.log_cubed_bound, induced_hom_spec, hlg])

private theorem card_of_span_eq_card {ι : Type} [Fintype ι] (U : M.Sub ι) : finite_strict_complete_distance.log_cubed_bound (st.e_inv_mono ι U) =
    finite_strict_complete_distance.log_cubed_bound U := by
  refine mul_left_cancel₀ (fintype_card_nonzero (n := n)) ?_
  rw [← st.log_cubed_bound, e_inv_mono_spec, finite_strict_complete_distance.entropy_pi_eq_sum]
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem e_inv_mono_sends_top_to_top {ι : Type} [Fintype ι] : st.e_inv_mono ι ⊤ = ⊤ :=
  st.e_injective (by rw [e_inv_mono_spec, matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_iinf_top, map_top])

private theorem span_preserves_inf {ι : Type} [Fintype ι] (U V : M.Sub ι) :
    st.e_inv_mono ι (U ⊓ V) = st.e_inv_mono ι U ⊓ st.e_inv_mono ι V :=
  st.e_injective (by rw [map_inf (st.e ι), e_inv_mono_spec, e_inv_mono_spec, e_inv_mono_spec]; exact matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_iinf_inf_distrib
                           (fun _ => U) fun _ => V)

private theorem span_prod_commutes {κ : Type} [Fintype κ] (U : κ → M.Sub Unit) :
    st.e (Unit × κ) (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun i => st.e_inv_mono Unit (U i)) = matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun _ : n =>
        matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod U := by
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_iinf_eq_inf_map, map_finset_inf]
  simp only [Function.comp_def, st.comap, st.e_inv_mono_spec, index_map_commutes_with]
  refine matroid_structure_entropy_decomposition_determinant_2.Sub.ext fun x => ?_
  simp only [matroid_structure_entropy_decomposition_determinant_2.Sub.finset_inf_sub_coe, Submodule.mem_finsetInf, Finset.mem_univ, forall_const,
    matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_of_linearMap_mem, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_iSup, Function.comp_apply]
  exact forall_comm

private theorem card_mul_sup_eq_sup_prod {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ 𝔽)
    (U : κ → M.Sub Unit) :
    (Fintype.card n : ℝ) * finite_strict_complete_distance.log_cubed_bound (⨆ i, matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun r => v r i) (st.e_inv_mono Unit (U i))) =
      finite_strict_complete_distance.log_cubed_bound (⨆ p : κ × n, matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun r => left_mul_matrix_block_algebraic_number_theory_minkowski_3 b v r p) (U p.1)) := by
  rw [finite_strict_complete_distance.sup_span_matrix_eq_map, ← st.log_cubed_bound, st.map, st.span_prod_commutes]
  exact congrArg finite_strict_complete_distance.log_cubed_bound (galois_correspondence_rank.blockExpand_sup_decomposition b v U)

private theorem module_action_property (A : admissible_structure_entropy_decomposition_determinant ℚ) (st : bounded_lattice_extension_data b A.M N) :
    A.transfer_structure_data N (st.e_inv_mono Unit) (st.lift_group_action_to_module A.act A.log_bound_invariant) where
  log_cubed_bound := st.card_of_span_eq_card
  top := st.e_inv_mono_sends_top_to_top
  act g S := st.e_injective (by
    show st.e _ ((st.induced_hom (A.act.hom g)).app Unit (st.e_inv_mono Unit S)) = _
    rw [induced_hom_spec, e_inv_mono_spec, e_inv_mono_spec, matroid_structure_entropy_decomposition_determinant_2.Hom.hom_commutes_with_sInf])
  pair _ _ _ _ a a' := by
    rw [← span_preserves_inf, finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.val_unfold, card_of_span_eq_card]
  power := fun {_} c {_ _} _ _ v x a hx => mul_left_cancel₀ (fintype_card_nonzero (n := n)) (by
    rw [st.card_mul_sup_eq_sup_prod, st.card_mul_sup_eq_sup_prod]
    exact A.power c (left_mul_matrix_block_algebraic_number_theory_minkowski_3 b v) (fun p => x p.1) (fun p => a p.1) fun p j => hx p.1 j)

end bounded_lattice_extension_data
end Stable

theorem main_theorem_9 : nonempty_reduction_data_exists := by
  intro upper_range_set_is_closed A 𝔽 _ _ ω
  let b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽 := Basis.localizationLocalization ℚ (nonZeroDivisors ℤ) 𝔽 ω
  have : Nonempty (Fin (finrank ℚ 𝔽)) := b.index_nonempty
  obtain ⟨N, ⟨st⟩⟩ := upper_range_set_is_closed 𝔽 _ b A.M
  exact ⟨{ b := b
           b_eq := fun j => Basis.localizationLocalization_apply ℚ (nonZeroDivisors ℤ) 𝔽 ω j
           B := (bounded_lattice_extension_data.module_action_property A st).phi_lattice_hom_def
           st := st
           act := fun g _ _ S => st.induced_hom_spec (A.act.hom g) S
           ext := st.e_inv_mono
           poly_eq_of_sum_type := fun _ _ U => st.e_inv_mono_spec U
           step := fun _ _ => rfl }⟩

end bounded_height_framework.algebraic_number_theory_minkowski

end

end

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module

universe u

section section_start_12
variable {K G T : Type} [Field K] [CommRing G]

private theorem dedekind_independence_span_full (s : Finset T) (χ : T → G →+* K) (hχ : Set.InjOn χ s) :
    Submodule.span K (Set.range fun a : G => fun τ : s => χ τ a) = ⊤ := by
  classical
  by_contra kernel_nonzero
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 kernel_nonzero)
  have lin : LinearIndependent K (fun τ : s => ((χ τ : G →* K) : G → K)) :=
    (linearIndependent_monoidHom G K).comp (fun τ : s => (χ τ : G →* K)) fun τ τ' h =>
      Subtype.ext (hχ τ.2 τ'.2 (RingHom.ext fun a => DFunLike.congr_fun h a))
  have coef : ∀ τ : s, f (fun σ => if τ = σ then 1 else 0) = 0 := by
    refine Fintype.linearIndependent_iff.1 lin (fun τ => f (fun σ => if τ = σ then 1 else 0))
        (funext fun a => ?_)
    have h0 : f (fun τ : s => χ τ a) = 0 := hle (Submodule.subset_span ⟨a, rfl⟩)
    rw [LinearMap.pi_apply_eq_sum_univ] at h0
    simpa [Finset.sum_apply, mul_comm] using h0
  exact hf (LinearMap.ext fun v => by rw [LinearMap.pi_apply_eq_sum_univ]; simp [coef])

private def block_matrix_from_family {κ μ : Type} (s : Finset T) (R : T → Matrix κ μ K) : Matrix (κ × s) μ K :=
  Matrix.of fun p i => R p.2 p.1 i

variable {μ κ : Type} [Fintype μ] [Fintype κ] {M : finite_strict_complete_distance.{u} K}

private theorem map_of_twisted_matrix_eq_prod (s : Finset T) (χ : T → G →+* K) (hχ : Set.InjOn χ s)
    (R : T → Matrix κ μ K)
    (ρ : G → Matrix μ μ K) (hR : ∀ τ a, R τ * ρ a = χ τ a • R τ) {Z : M.Sub μ}
    (morphism_evaluation_at_points : ∀ a, Z.map (ρ a) ≤ Z) :
    Z.map (block_matrix_from_family s R) = matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun τ : s => Z.map (R τ) := by
  classical
  have row : ∀ (τ : s) (x : μ → M.W), base_tag_true M.W (R τ) x = fun k => base_tag_true M.W (block_matrix_from_family s R) x (k, τ) :=
    fun _ _ => rfl
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_iSup.2 fun τ => ⟨x, hx, row τ x⟩
  · intro x hx
    choose z hz hzx using fun τ : s => matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_map.1 (matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_iSup.1 hx τ)
    have idem : ∀ σ : s, ∃ w ∈ Z.1, ∀ τ : s,
        base_tag_true M.W (R τ) w = (if τ = σ then (1 : K) else 0) • base_tag_true M.W (R τ) (z σ) := by
      intro σ
      have span : ∀ v ∈ Submodule.span K (Set.range fun a : G => fun τ : s => χ τ a),
          ∃ w ∈ Z.1, ∀ τ : s, base_tag_true M.W (R τ) w = v τ • base_tag_true M.W (R τ) (z σ) := by
        intro v boolean_component_weight
        induction boolean_component_weight using Submodule.span_induction with
        | mem v boolean_component_weight =>
          obtain ⟨a, rfl⟩ := boolean_component_weight
          exact ⟨base_tag_true M.W (ρ a) (z σ), morphism_evaluation_at_points a ⟨z σ, hz σ, rfl⟩,
              fun τ => by rw [← mulVec_mul_assoc, hR, matrix_toLin_smul_apply]⟩
        | zero => exact ⟨0, Z.1.zero_mem, fun τ => by simp⟩
        | add v v' _ _ boolean_component_weight hv' =>
          obtain ⟨w, hw, e⟩ := boolean_component_weight
          obtain ⟨w', hw', e'⟩ := hv'
          exact ⟨w + w', Z.1.add_mem hw hw',
              fun τ => by rw [map_add, e, e', Pi.add_apply, add_smul]⟩
        | smul c v _ boolean_component_weight =>
          obtain ⟨w, hw, e⟩ := boolean_component_weight
          exact ⟨c • w, Z.1.smul_mem c hw,
              fun τ => by rw [map_smul, e, Pi.smul_apply, smul_eq_mul, mul_smul]⟩
      exact span _ (by rw [dedekind_independence_span_full s χ hχ]; trivial)
    choose w hw hwz using idem
    refine ⟨∑ σ, w σ, Z.1.sum_mem fun σ _ => hw σ, funext fun p => ?_⟩
    obtain ⟨k, τ⟩ := p
    have h := congrFun (row τ (∑ σ, w σ)) k
    rw [← h, map_sum, Finset.sum_apply]
    simp only [hwz, Pi.smul_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    exact congrFun (hzx τ) k

private theorem sum_rel_le_rel (s : Finset T) (χ : T → G →+* K) (hχ : Set.InjOn χ s)
    (R : T → Matrix κ μ K)
    (ρ : G → Matrix μ μ K) (hR : ∀ τ a, R τ * ρ a = χ τ a • R τ) {Z Z' : M.Sub μ}
    (morphism_evaluation_at_points : ∀ a, Z.map (ρ a) ≤ Z)
    (hZ' : ∀ a, Z'.map (ρ a) ≤ Z') :
    ∑ τ ∈ s, M.rel (Z'.map (R τ)) (Z.map (R τ)) ≤ M.rel Z' Z :=
  calc ∑ τ ∈ s, M.rel (Z'.map (R τ)) (Z.map (R τ)) = ∑ τ : s, M.rel (Z'.map (R τ)) (Z.map (R τ)) :=
        (Finset.sum_coe_sort s _).symm
    _ = M.rel (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun τ : s => Z'.map (R τ)) (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun τ : s => Z.map (R τ)) :=
        (distance_structure_entropy_decomposition_determinant.rel_pi_sum_decomposition _ _ _).symm
    _ = M.rel (Z'.map (block_matrix_from_family s R)) (Z.map (block_matrix_from_family s R)) := by
        rw [map_of_twisted_matrix_eq_prod s χ hχ R ρ hR hZ', map_of_twisted_matrix_eq_prod s χ hχ R ρ hR morphism_evaluation_at_points]
    _ ≤ M.rel Z' Z := distance_structure_entropy_decomposition_determinant.rel_le_of_monotone_val_preserving _ _ _ _

end section_start_12

section Extension
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}

private theorem left_mul_matrix_basis_entry {R S n ι : Type} [CommRing R] [CommRing S] [Algebra R S]
    [Fintype n]
    [DecidableEq n] [DecidableEq ι] (b : Basis n R S) (a : S) (k i : ι) (j j' : n) :
    left_mul_matrix_block_algebraic_number_theory_minkowski_3 b (a • (1 : Matrix ι ι S)) (k, j) (i, j') = if k =
        i then Algebra.leftMulMatrix b a j j' else 0 := by
  by_cases h : k = i
  · subst h
    simp [left_mul_matrix_block_algebraic_number_theory_minkowski_3]
  · simp [left_mul_matrix_block_algebraic_number_theory_minkowski_3, h]

private theorem base_change_preserves_matrix_product (L : Type) [CommRing L] {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) : matrix_map_int_to_ring L (s * t) = matrix_map_int_to_ring L s * matrix_map_int_to_ring L t :=
  Matrix.map_mul (f := Int.castRingHom L)

private theorem basis_change_int_matrix {n ι κ : Type} [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽)
    (t : Matrix κ ι ℤ) :
    left_mul_matrix_block_algebraic_number_theory_minkowski_3 b (matrix_map_int_to_ring 𝔽 t) = matrix_map_int_to_ring ℚ (scalar_block_matrix_algebraic_number_theory_minkowski_3 n t) := by
  ext ⟨k, j⟩ ⟨i, j'⟩
  simp only [left_mul_matrix_block_algebraic_number_theory_minkowski_3, scalar_block_matrix_algebraic_number_theory_minkowski_3, matrix_map_int_to_ring, Matrix.of_apply, Matrix.map_apply]
  rw [map_intCast (Algebra.leftMulMatrix b), ← Matrix.diagonal_intCast]
  by_cases h : j = j'
  · subst h
    simp
  · simp [h]

private theorem basis_repr_eq_omega_repr {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (hb : ∀ j, b j = ω j) (y : 𝓞 𝔽)
    (j : Fin (finrank ℚ 𝔽)) : b.repr (y : 𝔽) j = (ω.repr y j : ℚ) := by
  have e : (y : 𝔽) = ∑ i, ((ω.repr y i : ℤ) : ℚ) • b i := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [hb, Int.cast_smul_eq_zsmul]
  rw [e, b.repr_sum_self]

private theorem basis_change_scalar_ideal_matrix {ι : Type} [DecidableEq ι] {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽}
    (hb : ∀ j, b j = ω j) (a : 𝓞 𝔽) :
    left_mul_matrix_block_algebraic_number_theory_minkowski_3 b ((a : 𝔽) • (1 : Matrix ι ι 𝔽)) =
        matrix_map_int_to_ring ℚ (left_mul_matrix_block_algebraic_number_theory_minkowski_3 ω (a • (1 : Matrix ι ι (𝓞 𝔽)))) := by
  ext ⟨k, j⟩ ⟨i, j'⟩
  simp only [left_mul_matrix_basis_entry, matrix_map_int_to_ring, Matrix.map_apply]
  split_ifs
  · rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul, hb, ← basis_repr_eq_omega_repr hb]
    push_cast
    rfl
  · simp

private theorem commute_scalar_ideal_int_matrix {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (a : 𝓞 𝔽)
    (t : Matrix κ ι ℤ) :
    left_mul_matrix_block_algebraic_number_theory_minkowski_3 ω (a • (1 : Matrix κ κ (𝓞 𝔽))) * scalar_block_matrix_algebraic_number_theory_minkowski_3 (Fin (finrank ℚ 𝔽)) t =
      scalar_block_matrix_algebraic_number_theory_minkowski_3 (Fin (finrank ℚ 𝔽)) t * left_mul_matrix_block_algebraic_number_theory_minkowski_3 ω (a • (1 : Matrix ι ι (𝓞 𝔽))) := by
  ext ⟨k, j⟩ ⟨i, j'⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, left_mul_matrix_basis_entry, scalar_block_matrix_algebraic_number_theory_minkowski_3, mul_comm]

private theorem pair_scalar_ideal_eigenvalue (π : Pair 𝔽) {κ : Type} [Fintype κ] [DecidableEq κ] (a : 𝓞 𝔽) :
    embedding_matrix ω π κ * matrix_map_int_to_ring (algebraic_closure_zmod π.1) (left_mul_matrix_block_algebraic_number_theory_minkowski_3 ω (a • (1 : Matrix κ κ (𝓞 𝔽)))) =
        π.project_x a • embedding_matrix ω π κ := by
  ext k ⟨i, j⟩
  have key : ∑ j', π.project_x (ω j') * ((Algebra.leftMulMatrix ω a j' j : ℤ) : algebraic_closure_zmod π.1) =
      π.project_x a * π.project_x (ω j) := by
    have h1 : ∀ j', π.project_x (ω j') * ((Algebra.leftMulMatrix ω a j' j : ℤ) : algebraic_closure_zmod π.1) =
        π.project_x ((Algebra.leftMulMatrix ω a j' j) • ω j') := fun j' => by
          rw [map_zsmul, zsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl fun j' _ => h1 j', ← map_sum, ← map_mul]
    congr 1
    simp only [Algebra.leftMulMatrix_eq_repr_mul]
    exact ω.sum_repr (a * ω j)
  by_cases h : k = i
  · subst h
    simp [Matrix.mul_apply, Fintype.sum_prod_type, embedding_matrix, left_mul_matrix_basis_entry, matrix_map_int_to_ring, key]
  · simp [Matrix.mul_apply, Fintype.sum_prod_type, embedding_matrix, left_mul_matrix_basis_entry, matrix_map_int_to_ring, h]

private theorem pair_int_matrix_commute (π : Pair 𝔽) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι ℤ) :
    matrix_map_int_to_ring (algebraic_closure_zmod π.1) t * embedding_matrix ω π ι =
        embedding_matrix ω π κ * matrix_map_int_to_ring (algebraic_closure_zmod π.1) (scalar_block_matrix_algebraic_number_theory_minkowski_3 (Fin (finrank ℚ 𝔽)) t) := by
  classical
  ext k ⟨i, j⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, embedding_matrix, scalar_block_matrix_algebraic_number_theory_minkowski_3, matrix_map_int_to_ring, mul_comm]

end Extension

section Stable
variable {A : adelic_structure} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : number_field_lattice_compatibility A.toadmissible_structure_entropy_decomposition_determinant 𝔽 ω)

private theorem st_e_map_le_self {μ : Type} [Fintype μ] [DecidableEq μ] (U : E.B.M.Sub μ) (a : 𝓞 𝔽) :
    (E.st.e μ U).map (matrix_map_int_to_ring ℚ (left_mul_matrix_block_algebraic_number_theory_minkowski_3 ω (a • (1 : Matrix μ μ (𝓞 𝔽))))) ≤ E.st.e μ U := by
  rw [← basis_change_scalar_ideal_matrix E.b_eq, ← E.st.map]
  refine OrderHomClass.mono (E.st.e μ) ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [matrix_toLin_smul_apply, mulVec_one_x]
  exact U.1.smul_mem _ hx

private theorem red_module_invariant_under_scalar (P : Nat.Primes) {μ : Type} [Fintype μ] [DecidableEq μ] (U : E.B.M.Sub μ)
    (a : 𝓞 𝔽) :
    (A.red P (E.st.e μ U)).map (matrix_map_int_to_ring (algebraic_closure_zmod P) (left_mul_matrix_block_algebraic_number_theory_minkowski_3 ω (a • (1 : Matrix μ μ (𝓞 𝔽))))) ≤
      A.red P (E.st.e μ U) :=
  (A.transfer_map_matrix_compatibility P _ _).1.trans ((A.red P).monotone (st_e_map_le_self E U a))

end Stable

theorem main_result_placeholder_algebraic_number_theory_minkowski_3 : prime_implies_bijectivity_algebraic_number_theory_minkowski_2 := by
  intro prime A 𝔽 _ _ ω E P s ι κ _ _ t S
  classical
  have hY : E.st.e κ (S.map (matrix_map_int_to_ring 𝔽 t)) =
      (E.st.e ι S).map (matrix_map_int_to_ring ℚ (scalar_block_matrix_algebraic_number_theory_minkowski_3 (Fin (finrank ℚ 𝔽)) t)) := by
    rw [E.st.map, basis_change_int_matrix]
  refine le_trans ?_ (A.transfer_map_matrix_compatibility P (scalar_block_matrix_algebraic_number_theory_minkowski_3 (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S)).2
  have e1 : ∀ τ : 𝓞 𝔽 →+* witt_vector_over_Zp P, E.subgroup_map ⟨P, τ⟩ (S.map (matrix_map_int_to_ring 𝔽 t)) =
      (A.red P ((E.st.e ι S).map (matrix_map_int_to_ring ℚ (scalar_block_matrix_algebraic_number_theory_minkowski_3 (Fin (finrank ℚ 𝔽)) t)))).map
          (embedding_matrix ω ⟨P, τ⟩ κ) :=
    fun τ => by rw [number_field_lattice_compatibility.subgroup_map, hY]
  have e2 : ∀ τ : 𝓞 𝔽 →+* witt_vector_over_Zp P, (E.subgroup_map ⟨P, τ⟩ S).map (matrix_map_int_to_ring _ t) =
      ((A.red P (E.st.e ι S)).map (matrix_map_int_to_ring (algebraic_closure_zmod P) (scalar_block_matrix_algebraic_number_theory_minkowski_3 (Fin (finrank ℚ 𝔽)) t))).map
          (embedding_matrix ω ⟨P, τ⟩ κ) :=
    fun τ => by rw [number_field_lattice_compatibility.subgroup_map, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map, pair_int_matrix_commute]
  simp only [e1, e2]
  have hZ' : ∀ a : 𝓞 𝔽, (A.red P ((E.st.e ι S).map (matrix_map_int_to_ring ℚ (scalar_block_matrix_algebraic_number_theory_minkowski_3 (Fin (finrank ℚ 𝔽)) t)))).map
      (matrix_map_int_to_ring (algebraic_closure_zmod P) (left_mul_matrix_block_algebraic_number_theory_minkowski_3 ω (a • (1 : Matrix κ κ (𝓞 𝔽))))) ≤
        A.red P ((E.st.e ι S).map (matrix_map_int_to_ring ℚ (scalar_block_matrix_algebraic_number_theory_minkowski_3 (Fin (finrank ℚ 𝔽)) t))) := fun a => by
    rw [← hY]
    exact red_module_invariant_under_scalar E P _ a
  have morphism_evaluation_at_points : ∀ a : 𝓞 𝔽, ((A.red P (E.st.e ι S)).map
      (matrix_map_int_to_ring (algebraic_closure_zmod P) (scalar_block_matrix_algebraic_number_theory_minkowski_3 (Fin (finrank ℚ 𝔽)) t))).map
      (matrix_map_int_to_ring (algebraic_closure_zmod P) (left_mul_matrix_block_algebraic_number_theory_minkowski_3 ω (a • (1 : Matrix κ κ (𝓞 𝔽))))) ≤
        (A.red P (E.st.e ι S)).map (matrix_map_int_to_ring (algebraic_closure_zmod P) (scalar_block_matrix_algebraic_number_theory_minkowski_3 (Fin (finrank ℚ 𝔽)) t)) := fun a => by
    rw [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map, ← base_change_preserves_matrix_product, commute_scalar_ideal_int_matrix, base_change_preserves_matrix_product, ← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map]
    exact matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono _ (red_module_invariant_under_scalar E P S a)
  refine sum_rel_le_rel s (fun τ => Pair.project_x ⟨P, τ⟩) ?_ (fun τ => embedding_matrix ω ⟨P, τ⟩ κ)
    (fun a => matrix_map_int_to_ring (algebraic_closure_zmod P) (left_mul_matrix_block_algebraic_number_theory_minkowski_3 ω (a • (1 : Matrix κ κ (𝓞 𝔽)))))
        (fun τ a => pair_scalar_ideal_eigenvalue ⟨P, τ⟩ a)
    morphism_evaluation_at_points hZ'
  intro τ _ τ' _ h
  exact (prime 𝔽 P).2 τ τ' fun a => DFunLike.congr_fun h a

end bounded_height_framework.algebraic_number_theory_minkowski

end

end
