module
public import Proofs.kahler_derivations_basis

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open AlgebraicGeometry NumberField V_structure

variable {k : Type} [Field k] [NumberField k] (V : V_structure k)

private theorem eval_theta_at_one_eq_algebra_map (θ : 𝓞 k) :
    V.normalized_coordinate_vector θ ⟨1, by omega⟩ = algebraMap k V.K (θ : k) := by
  simp [normalized_coordinate_vector, interleave_theta_powers, div_self (V.elem_map_nonzero 0)]

private theorem coord_even_indexed_family (θ : 𝓞 k) (i : Fin (V.M + 1)) :
    V.normalized_coordinate_vector θ ⟨2 * i.val, by have := i.isLt; omega⟩ = V.coord i / V.coord 0 := by
  have h₁ : (⟨2 * i.val / 2, by have := i.isLt; omega⟩ : Fin (V.M + 1)) = i :=
    Fin.ext (by simp)
  have h₂ : 2 * i.val % 2 = 0 := by omega
  simp only [normalized_coordinate_vector, interleave_theta_powers, h₁, h₂, pow_zero, mul_one]

private theorem algebraMap_image_in_adjoin (θ : 𝓞 k)
    (hgen : IntermediateField.adjoin ℚ {(θ : k)} = ⊤) (c : k) :
    algebraMap k V.K c ∈ IntermediateField.adjoin ℚ (Set.range (V.normalized_coordinate_vector θ)) := by
  let f : k →ₐ[ℚ] V.K := (algebraMap k V.K).toRatAlgHom
  have hθ : f (θ : k) ∈ IntermediateField.adjoin ℚ (Set.range (V.normalized_coordinate_vector θ)) := by
    have : f (θ : k) = V.normalized_coordinate_vector θ ⟨1, by omega⟩ := (eval_theta_at_one_eq_algebra_map V θ).symm
    rw [this]
    exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
  have hc : f c ∈ (IntermediateField.adjoin ℚ {(θ : k)}).map f := by
    refine ⟨c, ?_, rfl⟩
    rw [hgen]
    exact IntermediateField.mem_top
  rw [IntermediateField.adjoin_map, Set.image_singleton] at hc
  exact IntermediateField.adjoin_simple_le_iff.mpr hθ hc

private theorem ratio_adjoin_in_q_adjoin (θ : 𝓞 k)
    (hgen : IntermediateField.adjoin ℚ {(θ : k)} = ⊤) (b : Fin (V.M + 1)) {z : V.K}
    (hz : z ∈ Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b)) :
    z ∈ IntermediateField.adjoin ℚ (Set.range (V.normalized_coordinate_vector θ)) := by
  set L := IntermediateField.adjoin ℚ (Set.range (V.normalized_coordinate_vector θ))
  have hmem : ∀ i : Fin (V.M + 1), V.coord i / V.coord 0 ∈ L := fun i => by
    rw [← coord_even_indexed_family V θ i]
    exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    beta_reduce
    have h : V.coord i / V.coord b = (V.coord i / V.coord 0) / (V.coord b / V.coord 0) := by
      rw [div_div_div_cancel_right₀ (V.elem_map_nonzero 0)]
    rw [h]
    exact L.div_mem (hmem i) (hmem b)
  | algebraMap c => exact algebraMap_image_in_adjoin V θ hgen c
  | add x y _ _ hx hy => exact L.add_mem hx hy
  | mul x y _ _ hx hy => exact L.mul_mem hx hy

omit [NumberField k] in
private theorem germ_in_ratio_adjoin (b : Fin (V.M + 1))
    [Nonempty (V.adjoin_subalgebra b).1] (s : Γ(V.X, (V.adjoin_subalgebra b).1)) :
    V.X.germToFunctionField (V.adjoin_subalgebra b).1 s ∈
      Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b) := by
  rw [← V.formal_rationality_iff b]
  intro x hx
  exact ⟨V.X.presheaf.germ (V.adjoin_subalgebra b).1 x hx s,
    Scheme.algebraMap_germ_eq_germToFunctionField V.X hx s⟩

theorem primitive_element_generates_module_result : primitive_element_generates_module := by
  intro k _ _ V θ _ hgen
  obtain ⟨b, hb⟩ := V.teichmuller_cover (Nonempty.some inferInstance)
  have : Nonempty (V.adjoin_subalgebra b).1 := ⟨⟨_, hb⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen V.X (V.adjoin_subalgebra b).1 (V.adjoin_subalgebra b).2
  have cone_witt_cond : ∀ s : Γ(V.X, (V.adjoin_subalgebra b).1),
      algebraMap Γ(V.X, (V.adjoin_subalgebra b).1) V.K s ∈
        IntermediateField.adjoin ℚ (Set.range (V.normalized_coordinate_vector θ)) := fun s =>
    ratio_adjoin_in_q_adjoin V θ hgen b (germ_in_ratio_adjoin V b s)
  refine eq_top_iff.mpr fun y _ => ?_
  obtain ⟨⟨a, s⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (nonZeroDivisors Γ(V.X, (V.adjoin_subalgebra b).1)) y
  show IsLocalization.mk' V.K a s ∈ _
  rw [IsFractionRing.mk'_eq_div]
  exact IntermediateField.div_mem _ (cone_witt_cond a) (cone_witt_cond s)

end bounded_height_framework.V.extended_scheme_height_properties
