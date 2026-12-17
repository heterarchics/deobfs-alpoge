import Proofs.irreducibility_framework
import Proofs.analytic_resultant_continuity

set_option autoImplicit false

noncomputable section

open MvPolynomial derivation_frame_existence Topology

namespace ideal_saturation_main_theorems
namespace gen_ring_hom_compatibility
variable {N : ℕ} {A B K J J' : Type} [CommRing A] [CommRing B] [Field K] (φ : A →+* B) (ψ : B →+* K)

theorem gen_commutes_with_ring_hom (G : J → exponential_map_posdef N A) : gen (span_2 φ G) = (gen G).map (map φ : exponential_map_posdef N A →+* exponential_map_posdef N B) := by
  rw [gen, gen, Ideal.map_span, ← Set.range_comp]
  rfl

theorem gen_comp_equiv (G : J → exponential_map_posdef N A) (x : Fin N → K) : is_pull_family (gen (span_2 φ G)) ψ x ↔ is_pull_family (gen G) (ψ.comp φ) x := by
  rw [gen_commutes_with_ring_hom]
  refine and_congr_right' ⟨fun h f m => (eval₂_map φ x ψ f).symm.trans (h _ (Ideal.mem_map_of_mem _ m)), fun h f m => ?_⟩
  have l : (gen G).map (map φ : exponential_map_posdef N A →+* exponential_map_posdef N B) ≤ RingHom.ker (eval₂Hom ψ x) :=
    Ideal.map_le_iff_le_comap.2 fun g q => (eval₂_map φ x ψ g).trans (h g q)
  exact l m

theorem gen_comp_subset (G : J → exponential_map_posdef N A) (x w : Fin N → K) (h : w ∈ base_to_add_hom (gen (span_2 φ G)) ψ x) : w ∈ base_to_add_hom (gen G) (ψ.comp φ) x := fun f m => by
  have := h (map φ f) ((gen_commutes_with_ring_hom φ G).ge (Ideal.mem_map_of_mem _ m))
  simpa only [pderiv_map, eval₂_map] using this

variable {σ : monomial_kind} (P : algebraic_patch_data σ A)

theorem eval_compose_ring_hom_id_eq_eval (β : Fin σ.q) (x : Fin σ.N' → K) (i : Fin σ.r) : (P.span_2 φ).scaled_y0 ψ β x i = P.scaled_y0 (ψ.comp φ) β x i :=
  funext fun j => by simp only [algebraic_patch_data.scaled_y0, algebraic_patch_data.span_2, eval₂_map]

theorem comp_gen_ring_hom_compatibility_3 (β : Fin σ.q) (x : Fin σ.N' → K) (w : Fin σ.r × Fin σ.n → Fin σ.N' → K) :
    (P.span_2 φ).eval_2 ψ β x w = P.eval_2 (ψ.comp φ) β x w := by
  simp only [algebraic_patch_data.eval_2, algebraic_patch_data.span_2, pderiv_map, eval₂_sub, eval₂_mul, eval₂_map]

theorem map_gen_ring_hom_compatibility {G : J → exponential_map_posdef σ.N A} {G' : J' → exponential_map_posdef σ.N' A} (h : patching_condition G G' P) : patching_condition (span_2 φ G) (span_2 φ G') (P.span_2 φ) := by
  refine ⟨fun β => ⟨(h.hom β).1.map φ, (h.hom β).2.1.map φ, fun i => ⟨congrArg (map φ) ((h.hom β).2.2 i).1, fun j => (((h.hom β).2.2 i).2 j).map φ⟩⟩,
    fun K _ ψ x o => ?_⟩
  have e : ∀ β, eval₂ ψ x ((P.span_2 φ).h β) = eval₂ (ψ.comp φ) x (P.h β) := fun β => eval₂_map φ x ψ _
  obtain ⟨a, b⟩ := h.matrix_factorization_consequence K (ψ.comp φ) x ((gen_comp_equiv φ ψ G' x).1 o)
  simp only [e, eval_compose_ring_hom_id_eq_eval, comp_gen_ring_hom_compatibility_3, gen_comp_equiv]
  exact ⟨a, fun β n => ⟨(b β n).1, fun β' n' => ⟨((b β n).2 β' n').1, fun w t => ((b β n).2 β' n').2 w fun c => gen_comp_subset φ ψ G' x _ (t c)⟩⟩⟩

theorem zero_ab {n d a b : ℕ} {G : J → exponential_map_posdef N A} (h : homogeneous_effective_property n d a b G) : homogeneous_effective_property n d 0 0 G := by
  obtain ⟨e, γ, -, c⟩ := h.2.2
  refine ⟨h.1, h.2.1, 0, fun _ _ => 1, fun _ _ => ?_, fun K _ ψ x n z => ?_⟩
  · rw [Nat.zero_mul]
    exact isHomogeneous_one _ _
  · obtain ⟨w, -, i, s, -⟩ := c K ψ x n z
    exact ⟨w, 1, i, s, one_ne_zero, fun l S => by simp⟩

theorem derivation_coeff_apply {k : Type} [CommRing k] [Algebra k A] (D : Derivation k A A) (F : exponential_map_posdef N A) (α : Fin N →₀ ℕ) : (extend_derivation_to_poly D F).coeff α = D (F.coeff α) := by
  simp only [extend_derivation_to_poly, coeff_sum, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

end gen_ring_hom_compatibility

theorem auxiliary_data_implies_triviality_propagation : auxiliary_data_spectral_sl2_analytic → triviality_implies_triviality := by
  intro o p k A J J' _ _ _ _ _ _ U Φ hU hΦ
  have holo : ∀ (N : ℕ) (f : exponential_map_posdef N A), coefficients_analytic_on U fun y => map (Φ y : A →+* ℂ) f := by
    intro N f α
    simp only [coeff_map]
    exact hΦ _
  refine ⟨fun N n d a b G hG => ⟨gen_ring_hom_compatibility.zero_ab hG, inductive_hypothesis.ideal_generator_map o.todiophantine_full_statement_extends_hypotheses G U (fun y => (Φ y : A →+* ℂ)) hG hU hΦ, fun q δ c y v ratio_le_sum_cross => ?_⟩,
    fun σ G G' P h h' hP => ⟨inductive_hypothesis.ideal_generator_map o.todiophantine_full_statement_extends_hypotheses G U (fun y => (Φ y : A →+* ℂ)) h hU hΦ, inductive_hypothesis.ideal_generator_map o.todiophantine_full_statement_extends_hypotheses G' U (fun y => (Φ y : A →+* ℂ)) h' hU hΦ,
      fun β => ⟨holo _ _, holo _ _, fun _ _ => holo _ _⟩, fun y _ => gen_ring_hom_compatibility.map_gen_ring_hom_compatibility _ P hP⟩⟩
  funext j
  ext α
  simp only [tuple_l_a_P_Q_R, one_point_from_gamma, span_2, coeff_sum, coeff_monomial, coeff_map, Finset.sum_apply, Pi.smul_apply, coeff_smul, smul_eq_mul,
    gen_ring_hom_compatibility.derivation_coeff_apply, RingHom.coe_coe]
  rw [Finset.sum_ite_eq']
  split_ifs with hα
  · exact ratio_le_sum_cross _
  · have h0 : (G j).coeff α = 0 := by
      refine (hG.1 j).coeff_eq_zero fun total_coeff_degree => hα ?_
      rw [bounded_multi_indices, Finset.mem_finsuppAntidiag]
      exact ⟨(Finsupp.degree_eq_sum α).symm.trans total_coeff_degree, Finset.subset_univ _⟩
    simp [h0]

end ideal_saturation_main_theorems
