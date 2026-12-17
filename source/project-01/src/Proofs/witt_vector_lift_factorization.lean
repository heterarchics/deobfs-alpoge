module
public import Proofs.bounded_nilpotent_factorization

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_vector_filtration_construction
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {K A E : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A] [Ring E] [Algebra K E]

def fg_implies_finite_span {t : spanning_communicator_condition dep →₀ E} (ht : multiplicative_homomorphism_structure p K t) (f : A →ₐ[K] E) : smooth_nonvanishing_theta_structure K A (ι → ℕ) where
  G S := (span_power p K t S).comap f.toLinearMap
  mono h := Submodule.comap_mono (Submodule.span_mono fun _ ⟨I, hI, e⟩ => ⟨I, h _ hI, e⟩)
  one h := Submodule.subset_span ⟨0, by rwa [weight_zero_is_zero], by simp [ht.zero]⟩
  mul h x y hx hy := by simpa using ht.mul_mem_weierstrass_pow h hx hy

theorem comap_submodule_filter_membership {t : spanning_communicator_condition dep →₀ E} (ht : multiplicative_homomorphism_structure p K t) {f : A →ₐ[K] E} {S : (ι → ℕ) → Prop} {x : A} :
    x ∈ (fg_implies_finite_span ht f).G S ↔ f x ∈ span_power p K t S := Iff.rfl

variable [CharP K p] {D : ℕ} {t : spanning_communicator_condition (shifted_j dep) →₀ E} {f : A →ₐ[K] E}

theorem indep_exists_block (hc : additive_polynomial_condition p c) (ht : multiplicative_homomorphism_structure p K t)
    (h_k_g_snd : ∀ I (β : tree_node_tree_pullback_submodule dep), p ^ (D + β.1.2 + 1) ≤ iterated_power_tower_bounded_height_finiteness p I β → t I = 0) (hf : Function.Injective f)
    {T : computable_with_exp_bound A (shifted_j dep)} (hT : multiplicative_evaluation_structure_graded_ideal_witt_constructions_2 p T) (hcoeff : ∀ I, f (T.coeff I) = t I)
    (complex_sign_to_zmod2 : ∀ y : valuation_ring_structure p (tree_node_tree_pullback_submodule dep) K, f (ev A (shifted_j dep) (valuation_ring_structure.map (algebraMap K A) y) T) = val t y) :
    ∃ n M, partition_block p (fg_implies_finite_span ht f) D n ∧ (∀ β : tree_node_tree_pullback_submodule dep, D + β.1.2 + 1 ≤ M) ∧ ∀ z : tree_node_tree_pullback_submodule dep → ℤ, val t (int_to_witt_vector p K z) =
      f (∏ β, ∏ i ∈ Finset.range M, witt_vector_product_expression c (β.1.2 + 1) (z β : WittVector p A) (n β i)) := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun β : tree_node_tree_pullback_submodule dep => D + β.1.2 + 1
  obtain ⟨n, h1, h2, h3⟩ := hT.gen_from_step_converse hc K M fun I β hI => hf (by
    rw [hcoeff, map_zero, h_k_g_snd I β ((Nat.pow_le_pow_right (Fact.out : p.Prime).pos (hM β)).trans hI)])
  refine ⟨n, M, ⟨fun β i => ?_, h2, fun β x hx => hf ?_⟩, hM, fun z => ?_⟩
  · refine (Submodule.span_le.2 ?_ : divided_power_coefficient_submodule p K T _ ≤ _) (h1 β i)
    rintro _ ⟨I, hI, rfl⟩
    exact (comap_submodule_filter_membership ht).2 (Submodule.subset_span ⟨I, hI, hcoeff I⟩)
  · have hb : span_power p K t (fun w => p ^ (D + β.1.2 + 1) ≤ w β) ≤ ⊥ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨I, hI, rfl⟩
      exact h_k_g_snd I β hI
    rw [map_zero]
    exact hb ((comap_submodule_filter_membership ht).1 hx)
  · rw [← complex_sign_to_zmod2, valuation_ring_structure.witt_map_teichmuller_graded_ideal_witt_constructions, h3, map_prod (ev A _ _)]
    refine congrArg f (Finset.prod_congr rfl fun β _ => ?_)
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ => weier_element_evaluation_formula (proj_zero_on_disjoint K) z β i _

omit [CharP K p] in
theorem shift_comap_in_supremum {ht : multiplicative_homomorphism_structure p K t} {S : spanning_communicator_condition dep → Prop} {x : A}
    (hx : x ∈ ((fg_implies_finite_span ht f).reindex_T (shift p D)).G S) : f x ∈ ⨆ s ∈ {s | S s}, span_of_frobenius_family p K D t s := by
  refine (Submodule.span_le.2 ?_ : span_power p K t _ ≤ _) ((comap_submodule_filter_membership ht).1 hx)
  rintro _ ⟨I, ⟨s, hs, hI⟩, rfl⟩
  exact le_iSup₂_of_le (f := fun s (_ : s ∈ {s | S s}) => span_of_frobenius_family p K D t s) s hs le_rfl
    (Submodule.subset_span ⟨I, congrFun hI, rfl⟩)

theorem lift_construction_from_factorization (hc : additive_polynomial_condition p c) {ht : multiplicative_homomorphism_structure p K t} {n : tree_node_tree_pullback_submodule dep → ℕ → A} (h : partition_block p (fg_implies_finite_span ht f) D n) {M' : ℕ}
    {ν : ι → ℕ → A} (g : bounded_nilpotent_factorization_data p c (fg_implies_finite_span ht f) D n M' ν) {M : ℕ} (hM : ∀ β : tree_node_tree_pullback_submodule dep, D + β.1.2 + 1 ≤ M)
    (complex_sign_to_zmod2 : ∀ z : tree_node_tree_pullback_submodule dep → ℤ, val t (int_to_witt_vector p K z) =
      f (∏ β, ∏ i ∈ Finset.range M, witt_vector_product_expression c (β.1.2 + 1) (z β : WittVector p A) (n β i))) :
    Lift p K D t (product_expansion_from_integer_weights p dep c K) (f.comp (aeval fun β : tree_node_tree_pullback_submodule dep => ν β.1.1 (dep β.1.1 - 1 - β.1.2)))
      fun β => f (n β D) where
  in_ball β := by
    refine (comap_submodule_filter_membership ht).1 ((fg_implies_finite_span ht f).mono ?_ (h.shifted_filtration_single β 0))
    rintro _ ⟨_, rfl, rfl⟩ γ
    rfl
  lead a L hL hL' := by
    have e : (L.map fun β => f (n β D) ^ a β).prod = f (∏ β, n β D ^ a β) := by
      rw [← Finset.eq_univ_of_forall (s := L.toFinset) fun β => List.mem_toFinset.2 (hL' β),
        List.prod_toFinset _ hL, map_list_prod, List.map_map]
      simp [Function.comp_def]
    rw [e, AlgHom.comp_apply, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp), ← map_sub]
    exact shift_comap_in_supremum (g.lead h hc a)
  point z := by
    have hR : additive_relation fun u w : tree_node_tree_pullback_submodule dep → ℕ => ∀ β, w β ≤ u β :=
      ⟨fun _ => le_rfl, fun _ _ _ _ h h' β => add_le_add (h β) (h' β)⟩
    refine ⟨f (∏ β, def_witt_product_neg_z p c D n β (z β.1.1)), (comap_submodule_filter_membership ht).1 ?_, ?_⟩
    · have := (fg_implies_finite_span ht f).mem_filtration_prod hR Finset.univ (a := fun β => Pi.single β (2 * p ^ (D + β.1.2)))
        (x := fun β => def_witt_product_neg_z p c D n β (z β.1.1)) fun β _ => (fg_implies_finite_span ht f).mono (fun w hw γ => by
          by_cases e : γ = β
          · simpa [e] using hw.1
          · simp [hw.2 γ e]) (h.def_witt_product_neg_z_filtration hc β _)
      rwa [Finset.univ_sum_single fun β : tree_node_tree_pullback_submodule dep => 2 * p ^ (D + β.1.2)] at this
    · have e : aeval (fun β : tree_node_tree_pullback_submodule dep => ν β.1.1 (dep β.1.1 - 1 - β.1.2)) (product_expansion_from_integer_weights p dep c K z) =
          ∏ β : tree_node_tree_pullback_submodule dep, witt_vector_product_expression c (dep β.1.1) (z β.1.1 : WittVector p A) (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) := by
        rw [product_expansion_from_integer_weights, map_prod]
        refine Finset.prod_congr rfl fun β _ => ?_
        rw [← RingHom.coe_coe, witt_product_commutes_with_ring_hom, int_to_witt_vector, map_intCast, RingHom.coe_coe, aeval_X]
      rw [complex_sign_to_zmod2, ← map_mul, ← Finset.prod_mul_distrib, AlgHom.comp_apply, e, ← map_sub,
        Finset.prod_congr rfl fun β _ => h.witt_product_cancellation hc β (z β.1.1) (hM β)]
      exact (comap_submodule_filter_membership ht).1 (g.evaluation_2 h hc z)
  top β := by
    obtain ⟨q, hq, hq'⟩ := h.witt_product_polynomial_eval hc β
    refine ⟨f (def_witt_product_neg_z p c D n β ((p : ℤ) ^ β.1.2)), (comap_submodule_filter_membership ht).1 (h.def_witt_product_neg_z_filtration hc β _), q, hq, ?_⟩
    rw [complex_sign_to_zmod2, Finset.prod_eq_single β, ← map_mul, Pi.single_eq_same, h.witt_product_cancellation hc β _ (hM β), hq',
      ← map_pow, Polynomial.aeval_algHom_apply]
    · intro γ _ hγ
      rw [Pi.single_eq_of_ne hγ, Int.cast_zero]
      exact Finset.prod_eq_one fun i _ => ghost_coeff_at_zero_vanishes hc.zero _ _
    · exact fun hβ => absurd (Finset.mem_univ β) hβ

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_vector_filtration_construction
