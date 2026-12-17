module
public import Proofs.witt_vector_filtration_factorization

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_vector_filtration_construction
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {K A E : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A] [Ring E] [Algebra K E]

def height_bind_le {t : spanning_communicator_condition dep →₀ E} (ht : multiplicative_homomorphism_structure p K t) (f : A →ₐ[K] E) : compatible_family_truncated_gauge_approximation K A (ι → ℕ) where
  G S := (span_power p K t S).comap f.toLinearMap
  mono h := Submodule.comap_mono (Submodule.span_mono fun _ ⟨I, hI, e⟩ => ⟨I, h _ hI, e⟩)
  one h := Submodule.subset_span ⟨0, by rwa [map_zero_witt_vector_filtration_construction], by simp [ht.zero]⟩
  mul h x y hx hy := by simpa using ht.mul_mem_weierstrass_pow h hx hy

theorem membership_iff_image_membership {t : spanning_communicator_condition dep →₀ E} (ht : multiplicative_homomorphism_structure p K t) {f : A →ₐ[K] E} {S : (ι → ℕ) → Prop} {x : A} :
    x ∈ (height_bind_le ht f).G S ↔ f x ∈ span_power p K t S := Iff.rfl
variable [CharP K p] {D : ℕ} {t : spanning_communicator_condition (shifted_j dep) →₀ E} {f : A →ₐ[K] E}

theorem dep_surjective_index (hc : witt_vector_multiplicative_function p c) (ht : multiplicative_homomorphism_structure p K t)
    (h_k_g_snd : ∀ I (β : tree_node_tree_pullback_submodule dep), p ^ (D + β.1.2 + 1) ≤ iterated_power_tower_bounded_height_finiteness p I β → t I = 0) (hf : Function.Injective f)
    {T : main_hypotheses_bundle_automorphic_transfer_framework_2 A (shifted_j dep)} (hT : multiplicative_evaluation_structure_graded_ideal_witt_constructions_3 p T) (hcoeff : ∀ I, f (T.coeff I) = t I)
    (complex_sign_to_zmod2 : ∀ y : triplet_structure p (tree_node_tree_pullback_submodule dep) K,
      f (ev A (shifted_j dep) (triplet_structure.map (algebraMap K A) y) T) = val t y) :
    ∃ n M, partition_block p (height_bind_le ht f) D n ∧ (∀ β : tree_node_tree_pullback_submodule dep, D + β.1.2 + 1 ≤ M) ∧
      ∀ z : tree_node_tree_pullback_submodule dep → ℤ, val t (int_to_witt_vector p K z) =
        f (∏ β, ∏ i ∈ Finset.range M, witt_vector_product_expression c (β.1.2 + 1) (z β : WittVector p A) (n β i)) := by
  have hp := projection_zero_on_disjoint (p := p) K (A := A)
  obtain ⟨M, hM, valuation_subring_integral⟩ := inverse_error_bounded (p := p) T
  obtain ⟨n, hn, hnil, e⟩ := multiplicative_evaluation_structure_graded_ideal_witt_constructions_3.bounded_factorization hc K hT (D + M) fun I β h =>
    valuation_subring_integral I β ((Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Nat.le_add_left _ _)).trans h)
  refine ⟨n, _, ⟨fun β i => ?_, hnil, fun β x hx => hf ?_⟩, fun β => Nat.add_le_add_left (hM β) D,
    fun z => ?_⟩
  · refine (Submodule.span_le.2 ?_ : _ ≤ (height_bind_le ht f).G (· = Pi.single β (p ^ i))) (hn β i)
    rintro _ ⟨I, hI, rfl⟩
    exact Submodule.subset_span ⟨I, hI, hcoeff I⟩
  · rw [map_zero, ← Submodule.mem_bot K]
    refine (Submodule.span_le.2 ?_ : span_power p K t _ ≤ ⊥) ((membership_iff_image_membership ht).1 hx)
    rintro _ ⟨I, hI, rfl⟩
    exact h_k_g_snd I β hI
  · rw [← complex_sign_to_zmod2, show triplet_structure.map (algebraMap K A) (int_to_witt_vector p K z) = int_to_witt_vector p A z from
      funext fun l => map_intCast (WittVector.map _) _, e]
    simp only [map_prod, evaluation_of_witt_ghost hp]
    rfl
omit [CharP K p] in
theorem shift_membership_in_supremum {ht : multiplicative_homomorphism_structure p K t} {S : spanning_communicator_condition dep → Prop} {x : A}
    (hx : x ∈ ((height_bind_le ht f).preimage_2 (shift p D)).G S) : f x ∈ ⨆ s ∈ {s | S s}, span_of_frobenius_family p K D t s := by
  refine (Submodule.span_le.2 ?_ : span_power p K t _ ≤ _) ((membership_iff_image_membership ht).1 hx)
  rintro _ ⟨I, ⟨s, hs, e⟩, rfl⟩
  exact (le_iSup₂ (f := fun s _ => span_of_frobenius_family p K D t s) s hs)
    (Submodule.subset_span ⟨I, congrFun e, rfl⟩)
theorem lift_construction_witt_vector_filtration_construction (hc : witt_vector_multiplicative_function p c) {ht : multiplicative_homomorphism_structure p K t} {n : tree_node_tree_pullback_submodule dep → ℕ → A}
    (h : partition_block p (height_bind_le ht f) D n) {M' : ℕ} {ν : ι → ℕ → A} (g : filtration_factorization_data p c (height_bind_le ht f) D n M' ν) {M : ℕ}
    (hM : ∀ β : tree_node_tree_pullback_submodule dep, D + β.1.2 + 1 ≤ M)
    (complex_sign_to_zmod2 : ∀ z : tree_node_tree_pullback_submodule dep → ℤ, val t (int_to_witt_vector p K z) =
      f (∏ β, ∏ i ∈ Finset.range M, witt_vector_product_expression c (β.1.2 + 1) (z β : WittVector p A) (n β i))) :
    Lift p K D t (product_expansion_from_integer_weights p dep c K) (f.comp (aeval fun β : tree_node_tree_pullback_submodule dep => ν β.1.1 (dep β.1.1 - 1 - β.1.2)))
      fun β => f (n β D) := by
  refine ⟨fun β => ?_, fun a L hL hL' => ?_, fun z => ?_, fun β => ?_⟩
  · refine (membership_iff_image_membership ht).1 ((height_bind_le ht f).mono (fun w ⟨s, hs, e⟩ β' => by subst hs e; simp [shift])
      (h.shifted_ghost_single β 0))
  · have e1 : (L.map fun β => f (n β D) ^ a β).prod = f (∏ β, n β D ^ a β) := by
      simp only [← Finset.eq_univ_of_forall fun β => List.mem_toFinset.2 (hL' β),
        List.prod_toFinset _ hL, map_list_prod, List.map_map, Function.comp_def, map_pow]
    rw [e1, AlgHom.comp_apply, aeval_monomial, map_one, one_mul,
      Finsupp.prod_fintype _ _ fun _ => pow_zero _, ← map_sub]
    exact shift_membership_in_supremum (g.lead h hc a)
  · refine ⟨f (∏ β, def_witt_product_neg_z p c D n β (z β.1.1)), (membership_iff_image_membership ht).1 ((height_bind_le ht f).mono (fun w hw β => by
        simpa [Finset.sum_apply, Pi.single_apply] using hw β)
      ((height_bind_le ht f).mem_filtration_prod (R := fun a w : tree_node_tree_pullback_submodule dep → ℕ => w ≤ a) ⟨le_rfl, fun _ _ _ _ => add_le_add⟩
        Finset.univ (a := fun β => Pi.single β (2 * p ^ (D + β.1.2))) fun β _ =>
          (height_bind_le ht f).mono (fun w hw => Pi.le_def.2 fun β' => by
            rcases eq_or_ne β' β with rfl | hb <;> simp [hw.1, hw.2 _, *])
            (h.ghost_support_bound hc β (z β.1.1)))), ?_⟩
    rw [AlgHom.comp_apply, product_expansion_from_integer_weights, map_prod, complex_sign_to_zmod2, ← map_mul, ← Finset.prod_mul_distrib,
      Finset.prod_congr rfl fun β _ => h.product_telescoping_identity hc β (z β.1.1) (hM β), ← map_sub]
    convert (membership_iff_image_membership ht).1 (g.pointwise_algebraic_independence_and_height_bound h hc z) using 5
    exact (witt_vector_operation_commutes_with_ring_hom c _ (aeval (R := K) fun β : tree_node_tree_pullback_submodule dep => ν β.1.1 (dep β.1.1 - 1 - β.1.2)).toRingHom
      _ _).trans (by simp [int_to_witt_vector])
  · obtain ⟨q, zero_character_bounded_denominator, hq⟩ := h.monic_polynomial_factorization_witt_vector_filtration_construction hc β
    refine ⟨f (def_witt_product_neg_z p c D n β ((p : ℤ) ^ β.1.2)), (membership_iff_image_membership ht).1 (h.ghost_support_bound hc β _), q, zero_character_bounded_denominator, ?_⟩
    rw [complex_sign_to_zmod2, ← map_mul, Finset.prod_eq_single β, Pi.single_eq_same, h.product_telescoping_identity hc β _ (hM β),
      hq, ← Polynomial.aeval_algHom_apply, map_pow]
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, Int.cast_zero]
      refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun k _ => ?_
      rw [WittVector.zero_coeff, zero_mul, Finset.sum_eq_single 0, pow_zero, mul_one, hc.zero,
        Nat.cast_one]
      · exact fun j _ hj => by rw [zero_pow hj, mul_zero]
      · simp [pow_pos (Fact.out : p.Prime).pos]
    · exact fun h => absurd (Finset.mem_univ β) h
end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_vector_filtration_construction
