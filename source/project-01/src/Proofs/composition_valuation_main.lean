module
public import Proofs.modular_form_embedding_compat
public import Proofs.alg_indep_restriction
public import Proofs.splitting_field_trace_condition
public import Proofs.wronskian_product_rule

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
open bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds bounded_height_framework_2.gaussian_theta_transformations.Dual bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems algebraic_independence_specialization

public theorem main_theorem_composition_valuation_extension_main_theorems : verification_structure_A → auxiliary_system_monotonicity → dual_uniqueness_and_galois → algebra_homomorphism_extension_property → equivariance_preserving := by
  intro k h_theta_transform_3 hV hX K _ A m hm hg
  obtain ⟨F, _, _, ψ, hψ, hcov, hreg, hsum⟩ := existence_specialized_embedding k K A m hm hg
  have hbase : ∀ {Ω Ω' : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] [Field Ω'] [Algebra dual_algebraic_closure_Q Ω'] (l : Ω →ₐ[dual_algebraic_closure_Q] Ω'),
      (l : Ω →+* Ω').comp ((algebraMap dual_algebraic_closure_Q Ω).comp (algebraMap K dual_algebraic_closure_Q)) =
        (algebraMap dual_algebraic_closure_Q Ω').comp (algebraMap K dual_algebraic_closure_Q) := fun l => by
    rw [← RingHom.comp_assoc, l.comp_algebraMap]
  refine ⟨F, _, _, ψ, hψ, hcov, fun {_} => ⟨fun P χ hP => ?_, fun P R χ χ' B hP hR hB hind => ?_⟩⟩
  · obtain ⟨b, hb, hbv⟩ := hX K A.function_field_adjoin F (algebraMap K dual_algebraic_closure_Q) ψ hψ χ
      ((k.embedding_structure_valuation_independence_properties K ℂ A (lift_to_extended_index K)).2.1 P χ hP).1
    obtain ⟨-, ι, P₁, h₁, h₂⟩ := hsum
    have e : A.morphism_group_map (b : F →+* ℂ) (hbase b) P₁ = P := by
      have := ((k.embedding_structure_valuation_independence_properties K F A _).2.2.2 ℂ _ _ (hbase b)).2 _ _ h₁
      rw [hb] at this
      exact ((k.embedding_structure_valuation_independence_properties K ℂ A (lift_to_extended_index K)).1 χ ((k.embedding_structure_valuation_independence_properties K ℂ A (lift_to_extended_index K)).2.1 P χ hP).1).unique this hP
    have := ((k.embedding_structure_valuation_independence_properties K F A _).2.2.2 ℂ _ _ (hbase b)).2 _ _ h₂
    rw [map_neg, e] at this
    exact ⟨_, this, fun y => hbv _⟩
  have hχ := ((k.embedding_structure_valuation_independence_properties K ℂ A (lift_to_extended_index K)).2.1 P χ hP).1
  have hχ' := ((k.embedding_structure_valuation_independence_properties K ℂ A (lift_to_extended_index K)).2.1 R χ' hR).1
  obtain ⟨b, hb, hbv⟩ := hX K A.function_field_adjoin F (algebraMap K dual_algebraic_closure_Q) ψ hψ χ hχ
  obtain ⟨b', hb', mem_span_range⟩ := hX K A.function_field_adjoin F (algebraMap K dual_algebraic_closure_Q) ψ hψ χ' hχ'
  have hdis : preserves_linear_independence_valuation_independence_main_theorems b b' := by
    refine independence_of_complex_embeddings k.separable_independence_preservation_property hreg.1 b b' ?_
    have := alg_indep_field_embedding (b' : F →+* ℂ) B
      (fun e => IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨y, rfl⟩; exact hB y) (mem_span_range e)) hind
    rw [← hb] at this
    exact this
  obtain ⟨Φ, _, _, i₁, i₂, μ, P₀, Q₀, H_product_rule, h₁, h₂, h₃, group_convolution_form⟩ := computable_pair_computable_function_closure_5_2 k hψ hreg hsum
  obtain ⟨l, hl₁, hl₂⟩ := ((k.independence_axiom_property F F).2 ℂ b b').2.2 Φ i₁ i₂ H_product_rule hdis
  have htop := (((k.independence_axiom_property F F).2 Φ i₁ i₂).2.1.1 H_product_rule).2
  have c₁ : (l : Φ →+* ℂ).comp ((i₁ : F →+* Φ).comp ψ) = χ := by
    rw [← hb]; ext y; exact congrArg (fun f : F →ₐ[dual_algebraic_closure_Q] ℂ => f (ψ y)) hl₁
  have c₂ : (l : Φ →+* ℂ).comp ((i₂ : F →+* Φ).comp ψ) = χ' := by
    rw [← hb']; ext y; exact congrArg (fun f : F →ₐ[dual_algebraic_closure_Q] ℂ => f (ψ y)) hl₂
  have push := ((k.embedding_structure_valuation_independence_properties K Φ A _).2.2.2 ℂ (l : Φ →+* ℂ) _ (hbase l)).2
  have e₁ : A.morphism_group_map (l : Φ →+* ℂ) (hbase l) P₀ = P := by
    have := push _ _ h₁
    rw [c₁] at this
    exact ((k.embedding_structure_valuation_independence_properties K ℂ A (lift_to_extended_index K)).1 χ hχ).unique this hP
  have e₂ : A.morphism_group_map (l : Φ →+* ℂ) (hbase l) Q₀ = R := by
    have := push _ _ h₂
    rw [c₂] at this
    exact ((k.embedding_structure_valuation_independence_properties K ℂ A (lift_to_extended_index K)).1 χ' hχ').unique this hR
  have existence_special_eigenvector := push _ _ h₃
  rw [map_add, e₁, e₂] at existence_special_eigenvector
  have hsub : IntermediateField.adjoin dual_algebraic_closure_Q (Set.range (l.comp i₁) ∪ Set.range (l.comp i₂)) ≤
      IntermediateField.adjoin dual_algebraic_closure_Q (Set.range χ ∪ Set.range χ') := by
    rw [hl₁, hl₂, IntermediateField.adjoin_le_iff]
    rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
    · exact IntermediateField.adjoin_le_iff.2 (Set.subset_union_left.trans (IntermediateField.subset_adjoin _ _)) (hbv z)
    · exact IntermediateField.adjoin_le_iff.2 (Set.subset_union_right.trans (IntermediateField.subset_adjoin _ _)) (mem_span_range z)
  refine ⟨_, existence_special_eigenvector, fun y => hsub (adjoin_range_union_mem i₁ i₂ l htop _), fun D hD => ?_⟩
  have aeval_injective : AlgebraicIndependent dual_algebraic_closure_Q (χ' ∘ fun j => (m.coord j : A.function_field_adjoin)) := by
    rw [← hb']
    exact hreg.1.1.map' (f := b') b'.toRingHom.injective
  choose E _ hE using fun i : Fin A.dim => (h_theta_transform_3 (Fin A.dim) _).1 ⊥ (fun j => if i = j then 1 else 0)
    (alg_indep_bottom_field aeval_injective)
  have hz : ∀ i j, D i ((l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ (m.coord j)))) = 0 := fun i j => by
    rw [show (l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ (m.coord j))) = χ' (m.coord j) from RingHom.congr_fun c₂ _]
    exact hD i _
  have hz' : ∀ i j, E i ((l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ (m.coord j)))) = if i = j then 1 else 0 := fun i j => by
    rw [show (l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ (m.coord j))) = χ' (m.coord j) from RingHom.congr_fun c₂ _]
    exact hE i j
  have h_forall_b_y : ∀ i c, Fin.append D E i ((l : Φ →+* ℂ) (algebraMap dual_algebraic_closure_Q Φ c)) = 0 := fun i c => by
    rw [show (l : Φ →+* ℂ) (algebraMap dual_algebraic_closure_Q Φ c) = algebraMap dual_algebraic_closure_Q ℂ c from l.commutes c]
    exact Derivation.map_algebraMap _ _
  have h_approximation_2 : ∀ (φ₁ φ' : Φ) (x₁ x' : Fin (A.dim + A.dim) → Φ), eval_2 dual_algebraic_closure_Q φ₁ x₁ = eval_2 dual_algebraic_closure_Q φ' x' →
      pullback_section_to_ring φ₁ x₁ (l : Φ →+* ℂ) (Fin.append D E) = pullback_section_to_ring φ' x' (l : Φ →+* ℂ) (Fin.append D E) :=
    fun φ₁ φ' x₁ x' => ((hV dual_algebraic_closure_Q Φ (A.dim + A.dim) φ₁ x₁ (l : Φ →+* ℂ) (Fin.append D E) 1 0).1 h_forall_b_y).1 φ' x'
  have kernel_nonzero : (l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ m.coeff)) ≠ 0 := (map_ne_zero _).2 ((map_ne_zero _).2 hreg.2.1)
  have e₁ : pullback_section_to_ring (μ (ψ m.coeff) * i₂ (ψ m.coeff))
      (Fin.append (μ ∘ fun j => ψ (m.coord j)) (i₂ ∘ fun j => ψ (m.coord j))) (l : Φ →+* ℂ) (Fin.append D E) =
      (l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ m.coeff)) *
        pullback_section_to_ring (m.coeff : A.function_field_adjoin) (fun j => m.coord j) ((l : Φ →+* ℂ).comp ((μ : F →+* Φ).comp ψ)) D :=
    wronskian_append_product_rule _ _ _ _ _ _ _ hz hz'
  have e₂ : ∀ f : Φ, pullback_section_to_ring (f * i₂ (ψ m.coeff))
      (Fin.append (i₁ ∘ fun j => ψ (m.coord j)) (i₂ ∘ fun j => ψ (m.coord j))) (l : Φ →+* ℂ) (Fin.append D E) =
      (l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ m.coeff)) * pullback_section_to_ring f (i₁ ∘ fun j => ψ (m.coord j)) (l : Φ →+* ℂ) D :=
    fun f => wronskian_append_product_rule _ _ _ _ _ _ _ hz hz'
  have v₁ : pullback_section_to_ring (i₁ (ψ m.coeff)) (i₁ ∘ fun j => ψ (m.coord j)) (l : Φ →+* ℂ) D =
      pullback_section_to_ring (m.coeff : A.function_field_adjoin) (fun j => m.coord j) χ D := by
    rw [← c₁]; rfl
  rcases group_convolution_form with h | h
  · left
    have := e₁.symm.trans ((h_approximation_2 _ _ _ _ h).trans (e₂ _))
    rw [v₁] at this
    exact mul_left_cancel₀ kernel_nonzero this
  · right
    have h' : wedge_product_def μ i₂ (ψ m.coeff) (fun j => ψ (m.coord j)) = eval_2 dual_algebraic_closure_Q
        (-i₁ (ψ m.coeff) * i₂ (ψ m.coeff))
        (Fin.append (i₁ ∘ fun j => ψ (m.coord j)) (i₂ ∘ fun j => ψ (m.coord j))) := by
      rw [h]; simp only [wedge_product_def, eval_2, neg_mul, neg_smul]
    have := e₁.symm.trans ((h_approximation_2 _ _ _ _ h').trans (e₂ _))
    have v₂ : pullback_section_to_ring (-i₁ (ψ m.coeff)) (i₁ ∘ fun j => ψ (m.coord j)) (l : Φ →+* ℂ) D =
        -pullback_section_to_ring (m.coeff : A.function_field_adjoin) (fun j => m.coord j) χ D := by
      rw [← v₁]; simp only [pullback_section_to_ring, map_neg, neg_mul]
    rw [v₂] at this
    exact mul_left_cancel₀ kernel_nonzero this

end bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
