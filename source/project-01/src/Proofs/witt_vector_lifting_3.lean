import Proofs.witt_vector_frobenius_product

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.evaluation_continuity_factorization.witt_vector_frobenius_product
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_vector_filtration_construction MvPolynomial

namespace witt_coefficient_valuation_product

variable {p : ℕ} [Fact p.Prime]

theorem witt_coefficient_of_integer {S : Type} [CommRing S] (i : ℕ) (z : ℤ) :
    frobenius_iterate p i (z : WittVector p S) = z :=
  Function.iterate_fixed (map_intCast _ z) i

theorem valuation_product_formula_witt_coefficient_valuation_product {ι : Type} [Fintype ι] {dep : ι → ℕ} {c : ℕ → ℕ} {K A E : Type} [Field K] [CommRing A]
    [Algebra K A] [Ring E] [Algebra K E] {t : spanning_communicator_condition (shifted_j dep) →₀ E} {f : A →ₐ[K] E} {n : tree_node_tree_pullback_submodule dep → ℕ → A} {M : ℕ}
    (h : ∀ x : valuation_ring_structure p (tree_node_tree_pullback_submodule dep) K, val t x =
      f (∏ β, ∏ i ∈ Finset.range M, witt_vector_product_expression c (β.1.2 + 1) (WittVector.map (algebraMap K A) (frobenius_iterate p i (x β))) (n β i)))
    (z : tree_node_tree_pullback_submodule dep → ℤ) :
    val t (int_to_witt_vector p K z) = f (∏ β, ∏ i ∈ Finset.range M, witt_vector_product_expression c (β.1.2 + 1) (z β : WittVector p A) (n β i)) := by
  rw [h]
  refine congrArg f (Finset.prod_congr rfl fun β _ => Finset.prod_congr rfl fun i _ => ?_)
  rw [int_to_witt_vector, witt_coefficient_of_integer, map_intCast]

theorem aeval_witt_product_formula {ι : Type} [Fintype ι] {dep : ι → ℕ} {c : ℕ → ℕ} {K A : Type} [CommRing K] [CommRing A]
    [Algebra K A] (ν : ι → ℕ → A) (y : valuation_ring_structure p ι K) :
    aeval (fun β : tree_node_tree_pullback_submodule dep => ν β.1.1 (dep β.1.1 - 1 - β.1.2)) (root_of_unity_product dep c K y) =
      ∏ β : tree_node_tree_pullback_submodule dep, witt_vector_product_expression c (dep β.1.1)
        (WittVector.map (algebraMap K A) (frobenius_iterate p (dep β.1.1 - 1 - β.1.2) (y β.1.1)))
        (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) := by
  rw [root_of_unity_product, map_prod]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [← RingHom.coe_coe, witt_product_commutes_with_ring_hom, RingHom.coe_coe, aeval_X]
  congr 1
  ext k
  simp [WittVector.map_coeff]

end witt_coefficient_valuation_product

open witt_coefficient_valuation_product in
theorem lifting_with_approximation_existence_witt_vector_frobenius_product_3 (h1 : frobenius_verschiebung_commute) (h2 : support_concentration_of_coefficient) (h3 : product_coefficient_identity_witt_vector_frobenius_product) (h4 : witt_frobenius_map_truncation) (h5 : davenport_type_product_bound) :
    witt_coefficient_valuation_product := by
  intro p _ ι _ _ dep K _ _ _ _ c hc E _ _ D t ht h_k_g_snd
  obtain ⟨A, _, _, f, T, hf, hT, hcoeff, complex_sign_to_zmod2⟩ := ht.divided_power_lift_existence
  obtain ⟨n, M, h, hM, h_main_result_6⟩ := h1 p dep c K A E D t ht f T hc h_k_g_snd hf hT hcoeff complex_sign_to_zmod2
  obtain ⟨M', ν, g⟩ := h.exists_factorization_data hc
  refine ⟨_, _, lift_construction_from_factorization hc h g hM (valuation_product_formula_witt_coefficient_valuation_product h_main_result_6), fun x y hxy => ?_⟩
  have hR : additive_relation fun u w : tree_node_tree_pullback_submodule dep → ℕ => ∀ β, w β ≤ u β :=
    ⟨fun _ => le_rfl, fun _ _ _ _ h h' β => add_le_add (h β) (h' β)⟩
  refine ⟨f (∏ β, witt_product_range c D n β (x β)), (comap_submodule_filter_membership ht).1 ?_, ?_⟩
  · have := (fg_implies_finite_span ht f).mem_filtration_prod hR Finset.univ (a := fun β => Pi.single β (2 * p ^ (D + β.1.2)))
      (x := fun β => witt_product_range c D n β (x β)) fun β _ => (fg_implies_finite_span ht f).mono (fun w hw γ => by
        by_cases e : γ = β
        · simpa [e] using hw.1
        · simp [hw.2 γ e]) (h2 p dep c K A (fg_implies_finite_span ht f) D n h hc β (x β))
    rwa [Finset.univ_sum_single fun β : tree_node_tree_pullback_submodule dep => 2 * p ^ (D + β.1.2)] at this
  · rw [AlgHom.comp_apply, aeval_witt_product_formula, h_main_result_6, ← map_mul, ← Finset.prod_mul_distrib,
      Finset.prod_congr rfl fun β _ => h3 p dep c K A (fg_implies_finite_span ht f) D n h hc β (x β) M (hM β),
      ← h4 p dep c K A (fg_implies_finite_span ht f) D n h hc y x hxy, ← map_sub]
    exact (comap_submodule_filter_membership ht).1 (h5 p dep c K A (fg_implies_finite_span ht f) D n M' ν g h hc y)

end bounded_height_framework_2.algebraic_number_theory_minkowski.evaluation_continuity_factorization.witt_vector_frobenius_product
