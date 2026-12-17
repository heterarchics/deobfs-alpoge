import Proofs.witt_vector_approximation_4
import Proofs.weighted_degree_filtration_2
import Proofs.witt_vector_weight_filtration_4
import Proofs.witt_vector_coeff
import Proofs.finsupp_weight_frobenius

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.diophantine_approximation_main_4
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial
open bounded_height_framework.E.diophantine_approximation_main_4 (index_type_v1 index_type_v2 zero_label nonzero_label sum_lo_sq_times max_poly_weight hom system_polynomials_witt_vector_weight_filtration combined_aeval_witt witt_power_of_mapped_poly witt_power_of_variable conditional_index)

namespace finsupp_rename_embedding

def finsupp_rename_of_embedding {κ' κ : Type} (n : ℕ) (e : κ' → κ) (v : tree_node_tree_pullback_submodule fun _ : κ' => n) : tree_node_tree_pullback_submodule fun _ : κ => n :=
  ⟨(e v.1.1, v.1.2), v.2⟩

theorem finsupp_rename_injective {κ' κ : Type} (n : ℕ) {e : κ' → κ} (he : Function.Injective e) :
    Function.Injective (finsupp_rename_of_embedding n e) := by
  intro v w h
  have h' := congrArg Subtype.val h
  simp only [finsupp_rename_of_embedding, Prod.mk.injEq] at h'
  exact Subtype.ext (Prod.ext (he h'.1) h'.2)

theorem weighted_sum_map_domain_scaling {κ' κ : Type} (p n : ℕ) (e : κ' → κ) (a : grid_index_type fun _ : κ' => n) :
    degree_2 p 1 (Finsupp.mapDomain (finsupp_rename_of_embedding n e) a) = degree_2 p 1 a := by
  unfold degree_2
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [Finsupp.mapDomain_add, map_add, map_add, ha, hb]
  | single v m => rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single]; rfl

theorem rename_preserves_filtration {κ' κ : Type} (p : ℕ) (K : Type) [Field K] (n k : ℕ) {e : κ' → κ}
    (he : Function.Injective e) {F : computable_with_exp_bound K fun _ : κ' => n}
    (hF : F ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ' => n) K 1 1 ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ' => n) K 1 k) :
    rename (finsupp_rename_of_embedding n e) F ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) K 1 1 ⊓ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) K 1 k := by
  classical
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hF
  rw [weight_ge_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff] at h1
  rw [weight_le_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff] at h2
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · rw [weight_ge_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff, support_rename_of_injective (finsupp_rename_injective n he), Finset.coe_image]
    rintro _ ⟨b, hb, rfl⟩
    show 1 ≤ degree_2 p 1 _
    rw [weighted_sum_map_domain_scaling]
    exact h1 hb
  · rw [weight_le_submodule_graded_ideal_witt_constructions_2, mem_restrictSupport_iff, support_rename_of_injective (finsupp_rename_injective n he), Finset.coe_image]
    rintro _ ⟨b, hb, rfl⟩
    show degree_2 p 1 _ ≤ k
    rw [weighted_sum_map_domain_scaling]
    exact h2 hb

theorem compose_embedding_decreases_measure {κ' κ : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (n k : ℕ)
    (r : tree_truncation_data p κ (computable_with_exp_bound K fun _ : ι => n)) {e : κ' → κ} (he : Function.Injective e) :
    evaluation_submodule_bounded_height_framework p K n k (r ∘ e) ≤ evaluation_submodule_bounded_height_framework p K n k r := by
  rintro _ ⟨F, hF, rfl⟩
  refine ⟨rename (finsupp_rename_of_embedding n e) F, rename_preserves_filtration p K n k he hF, ?_⟩
  simp only [AlgHom.toLinearMap_apply, ev, aeval_rename]
  rfl

theorem hom_of_variable_maps_to_inl_variable {ι : Type} {s : ℕ} (w : ι → ℕ) (l : ι) :
    hom (φ := Unit) (s := s) w (max_poly_weight w (X l)) (X l : MvPolynomial ι ℤ) = X (Sum.inl l) := by
  classical
  simp only [hom, max_poly_weight, support_X, Finset.sum_singleton, Finset.sup_singleton, coeff_X, Finsupp.weight_single,
    one_smul, tsub_self, Finsupp.single_zero, add_zero, Finsupp.mapDomain_single]
  rfl

theorem graded_equality_with_reindexed {ι κ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (n k : ℕ) (τ : ι → ℝ) (u : ℕ → ι)
    (ρ : κ → MvPolynomial ι (witt_vector_over_Zp p)) (E : κ → ℕ) (x : index_type_v2 Empty Unit s) :
    combined_aeval_witt (s := s) p n k τ (fun i => i.elim) (mv_poly_variable_map u) x =
      eval_witt_polynomial_diophantine_approximation_main_9 p n (height_product_height_and_lattice_definitions n k τ E ρ u) (Sum.map Empty.elim id x) := by
  rcases x with i | ⟨⟨j, f⟩, a⟩
  · exact i.elim
  · fin_cases a <;> simp [combined_aeval_witt, eval_witt_polynomial_diophantine_approximation_main_9, height_product_height_and_lattice_definitions, system_polynomials_witt_vector_weight_filtration, mv_poly_variable_map, hom_of_variable_maps_to_inl_variable]

theorem eq_via_embedding_finsupp_rename_embedding {ι : Type} (p : ℕ) [Fact p.Prime] (n : ℕ) (u : ℕ → ι) (g : ℕ → ℕ) (j : ℕ) :
    witt_power_of_mapped_poly p n (mv_poly_variable_map u) (fun j _ => g j) j () = monomial_power_witt p n u g j () := by
  simp [witt_power_of_mapped_poly, monomial_power_witt, mv_poly_variable_map]

theorem eq_via_canonical_embedding {ι : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (n : ℕ) (g : ℕ → ℕ) (j : ℕ) :
    witt_power_of_variable (ι := ι) (s := s) p n (fun j _ => g j) j () = monomial_power_witt p n (index_injection (ι := ι) s) g j () := by
  simp [witt_power_of_variable, monomial_power_witt, index_injection]

end finsupp_rename_embedding

open finsupp_rename_embedding in
theorem module_diophantine_approximation_main_9 : finsupp_rename_embedding := by
  intro ι κ _ _ n s k hn hnk τ u g p _ ρ E hτ j hj hg A hA
  have hk : 1 ≤ k := le_trans hn hnk
  obtain ⟨h1, h2⟩ := bounded_height_framework.E.diophantine_approximation_main_4.main_result_implication_chain_witt_vector_weight_filtration bounded_height_framework.E.diophantine_approximation_main_4.instance_witt_vector_weight_filtration bounded_height_framework.E.diophantine_approximation_main_4.ghost_map_properties_witt_vector_weight_filtration_3
    bounded_height_framework.E.diophantine_approximation_main_4.coefficient_power_membership_holds ι Empty Unit n s k hn hnk τ (fun i => i.elim) (mv_poly_variable_map u) (fun j _ => g j) p hτ j hj ()
    (by simpa [mv_poly_variable_map] using hk) hg A hA
  rw [eq_via_embedding_finsupp_rename_embedding] at h1 h2
  rw [eq_via_canonical_embedding] at h2
  refine ⟨h1, ?_⟩
  have hr : combined_aeval_witt (s := s) p n k τ (fun i => i.elim) (mv_poly_variable_map u) =
      eval_witt_polynomial_diophantine_approximation_main_9 p n (height_product_height_and_lattice_definitions n k τ E ρ u) ∘ Sum.map Empty.elim id := funext (graded_equality_with_reindexed p n k τ u ρ E)
  have hinj : Function.Injective (Sum.map (Empty.elim : Empty → κ) (id : (Fin s × Unit) × Fin 2 → _)) :=
    Sum.map_injective.2 ⟨fun a => a.elim, Function.injective_id⟩
  rw [hr] at h2
  have hle := compose_embedding_decreases_measure p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (bounded_height_framework.E.diophantine_approximation_main_4.scaled_k_pow8 k) (eval_witt_polynomial_diophantine_approximation_main_9 p n (height_product_height_and_lattice_definitions n k τ E ρ u)) hinj
  exact (mul_le_mul' (sup_le_sup_left hle _) le_rfl) h2
