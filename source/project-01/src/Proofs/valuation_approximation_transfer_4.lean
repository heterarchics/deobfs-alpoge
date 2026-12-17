module
public import Proofs.adjoin_divisibility_independence
public import Proofs.map_coefficients_eval
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.Polynomial.GaussLemma

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems
open IntermediateField Polynomial

namespace adjoin_linear_independence_valuation

theorem main_result_internal (h₁ : linear_independence_preservation_adjoin_linear_independence_valuation) (h₂ : integral_closure_in_adjoin) : adjoin_linear_independence_valuation := by
  intro k F E Ω _ _ _ _ _ _ _ _ _ _ a g T hsep hind n x hx
  haveI := hsep
  set K₀ : IntermediateField k F := adjoin k (Set.range T) with hK₀
  set t : Fin g → Ω := a ∘ T with ht
  set K : IntermediateField k Ω := adjoin k (Set.range t) with hK
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : K₀.map a = K := by
    rw [hK₀, hK, IntermediateField.adjoin_map, ← Set.range_comp]
  let ψ : K₀ ≃ₐ[k] K := (IntermediateField.equivMap K₀ a).trans (IntermediateField.equivOfEq map_commutes_homogeneous_component_linear_forms_and_integrality_conditions)
  have hψ : ∀ y : K₀, ((ψ y : K) : Ω) = a y := fun y => rfl
  have hint : ∀ y : F, IsIntegral K₀ y := Algebra.IsSeparable.isIntegral K₀
  let F' : IntermediateField K₀ F := adjoin K₀ (Set.range x)
  haveI : FiniteDimensional K₀ F' := IntermediateField.finiteDimensional_adjoin (fun y _ => hint y)
  haveI : Algebra.IsSeparable K₀ F' := Algebra.isSeparable_tower_bot_of_isSeparable K₀ F' F
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K₀ F'
  set θ : F := (α : F) with h_theta_def
  have linear_term_eq : ∀ i, x i ∈ K₀⟮θ⟯ := by
    intro i
    have h1 : x i ∈ F' := IntermediateField.subset_adjoin K₀ _ ⟨i, rfl⟩
    have h2 : (⟨x i, h1⟩ : F') ∈ K₀⟮α⟯ := by rw [hα]; trivial
    have h3 : (K₀⟮α⟯).map F'.val = K₀⟮θ⟯ := by
      rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
    rw [← h3, ← SetLike.mem_coe, IntermediateField.coe_map]
    exact ⟨_, h2, rfl⟩
  have hθ : IsIntegral K₀ θ := hint θ
  let pb := IntermediateField.adjoin.powerBasis hθ
  have hdim : pb.dim = (minpoly K₀ θ).natDegree := IntermediateField.adjoin.powerBasis_dim hθ
  let rep : Fin n → Fin pb.dim → K₀ := fun i => pb.basis.repr ⟨x i, linear_term_eq i⟩
  have exp_nilpotent_intertiner : ∀ i, x i = ∑ j, (rep i j : F) * θ ^ (j : ℕ) := by
    intro i
    have := congrArg (fun y : K₀⟮θ⟯ => (y : F)) (pb.basis.sum_repr ⟨x i, linear_term_eq i⟩)
    simp only [pb.basis_eq_pow, IntermediateField.adjoin.powerBasis_gen, IntermediateField.coe_sum,
      IntermediateField.coe_smul, IntermediateField.coe_pow, IntermediateField.AdjoinSimple.coe_gen,
      Algebra.smul_def, IntermediateField.algebraMap_apply] at this
    exact this.symm
  have a_expand_series : ∀ i, a (x i) = ∑ j, a (rep i j : F) * a θ ^ (j : ℕ) := by
    intro i; rw [exp_nilpotent_intertiner i]; simp only [map_sum, map_mul, map_pow]
  have cone_height_bound : ∀ y : Ω, y ∈ K → y ∈ adjoin E (Set.range t) := by
    intro y hy
    have : K ≤ (adjoin E (Set.range t)).restrictScalars k :=
      IntermediateField.adjoin_le_iff.mpr (fun z hz => IntermediateField.subset_adjoin E _ hz)
    exact this hy
  let M : IntermediateField K Ω :=
    (adjoin E (Set.range t)).toSubfield.toIntermediateField (fun y => cone_height_bound _ y.2)
  have h_aeval_zero_15 : ∀ p : K₀[X], aeval (a θ) (p.map (ψ : K₀ →+* K)) = a (aeval θ p) := by
    intro p
    have hc : (algebraMap K Ω).comp (ψ : K₀ →+* K) = (a : F →+* Ω).comp (algebraMap K₀ F) := by
      ext y; exact hψ y
    rw [aeval_def, aeval_def, eval₂_map, hc]
    exact (Polynomial.hom_eval₂ p (algebraMap K₀ F) (a : F →+* Ω) θ).symm
  have hf₀ : (minpoly K₀ θ).Monic := minpoly.monic hθ
  have bounded_integral_power_and_root : aeval (a θ) ((minpoly K₀ θ).map (ψ : K₀ →+* K)) = 0 := by
    rw [h_aeval_zero_15, minpoly.aeval, map_zero]
  have all_integral : IsIntegral K (a θ) := ⟨_, hf₀.map _, by rwa [aeval_def] at bounded_integral_power_and_root⟩
  have h_is_integral_7 : IsIntegral M (a θ) := all_integral.tower_top
  have hdvd : minpoly M (a θ) ∣ ((minpoly K₀ θ).map (ψ : K₀ →+* K)).map (algebraMap K M) := by
    apply minpoly.dvd; rw [aeval_map_algebraMap, bounded_integral_power_and_root]
  have hlift := integralClosure.mem_lifts_of_monic_of_dvd_map M (hf₀.map _) (minpoly.monic h_is_integral_7) hdvd
  have h_minpoly_lifts : minpoly M (a θ) ∈ Polynomial.lifts (algebraMap K M) := by
    rw [Polynomial.lifts_iff_coeff_lifts] at hlift ⊢
    intro m
    obtain ⟨y, hy⟩ := hlift m
    have h_decomp_2 : IsIntegral K ((y : M) : Ω) := (y.2).map (IsScalarTower.toAlgHom K M Ω)
    have y_hyp : ((y : M) : Ω) ∈ K := h₂ k E Ω g t hind _ (y : M).2 h_decomp_2
    exact ⟨⟨_, y_hyp⟩, by rw [← hy]; rfl⟩
  obtain ⟨q, h_lifts_degree, hq_bound, q_exists_2⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic h_minpoly_lifts (minpoly.monic h_is_integral_7)
  have zero_character_bounded_denominator : aeval (a θ) q = 0 := by
    rw [← aeval_map_algebraMap M, h_lifts_degree, minpoly.aeval]
  have h_map_symm_map : (q.map (ψ.symm : K →+* K₀)).map (ψ : K₀ →+* K) = q := by
    rw [Polynomial.map_map]
    convert Polynomial.map_id
    ext y; simp
  have h_aeval_zero_12 : aeval θ (q.map (ψ.symm : K →+* K₀)) = 0 := by
    have h := h_aeval_zero_15 (q.map (ψ.symm : K →+* K₀))
    rw [h_map_symm_map, zero_character_bounded_denominator] at h
    exact (a : F →+* Ω).injective (by simpa using h.symm)
  have h_map_ne_zero_2 : q.map (ψ.symm : K →+* K₀) ≠ 0 := (q_exists_2.map _).ne_zero
  have total_coeff_degree : pb.dim ≤ (minpoly M (a θ)).natDegree := by
    rw [hdim, ← hq_bound]
    have := Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K₀ θ h_map_ne_zero_2 h_aeval_zero_12)
    rwa [Polynomial.natDegree_map] at this
  have house_pow_le_pow_house : LinearIndependent M (fun j : Fin pb.dim => a θ ^ (j : ℕ)) :=
    (linearIndependent_pow (K := M) (a θ)).comp (Fin.castLE total_coeff_degree) (Fin.castLE_injective total_coeff_degree)
  have hc : ∀ i j, a (rep i j : F) ∈ K := fun i j => by
    rw [← map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, ← SetLike.mem_coe, IntermediateField.coe_map]; exact ⟨_, (rep i j).2, rfl⟩
  have h_linear_map : LinearIndependent k (fun i j => a (rep i j : F)) := by
    rw [Fintype.linearIndependent_iff] at hx ⊢
    intro l hl
    apply hx l
    apply (a : F →+* Ω).injective
    have hj : ∀ j, ∑ i, l i • a (rep i j : F) = 0 := fun j => by
      simpa using congrFun hl j
    rw [map_zero]
    change a (∑ i, l i • x i) = 0
    simp only [map_sum, map_smul, a_expand_series, Finset.smul_sum, ← smul_mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hj, zero_mul, Finset.sum_const_zero]
  rw [Fintype.linearIndependent_iff]
  intro e he
  have hmem : ∀ j, ∑ i, algebraMap E Ω (e i) * a (rep i j : F) ∈ M := fun j =>
    (adjoin E (Set.range t)).sum_mem fun i _ =>
      (adjoin E (Set.range t)).mul_mem ((adjoin E (Set.range t)).algebraMap_mem _) (cone_height_bound _ (hc i j))
  have house_zero_eq_zero_house_function_and_theta_polynomials := Fintype.linearIndependent_iff.mp house_pow_le_pow_house (fun j => ⟨_, hmem j⟩) (by
    simp only [Algebra.smul_def, IntermediateField.algebraMap_apply]
    change ∑ j, (∑ i, algebraMap E Ω (e i) * a (rep i j : F)) * a θ ^ (j : ℕ) = 0
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ← a_expand_series]
    simpa [Algebra.smul_def] using he)
  have he0 := h₁ k E Ω g t hind n pb.dim _ hc h_linear_map e (fun j => by
    simpa using congrArg (fun m : M => (m : Ω)) (house_zero_eq_zero_house_function_and_theta_polynomials j))
  intro i
  rw [he0]
  rfl

end adjoin_linear_independence_valuation

public theorem main_result_2_unconditional : implication_from_correlation_to_separable_independence := fun _ =>
  adjoin_linear_independence_valuation.main_result_internal adjoin_linear_independence_valuation.linear_independence_preserved_under_field_extension_adjoin_linear_independence_valuation
    adjoin_linear_independence_valuation.main_theorem_3

end bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems
