import Proofs.word_membership_stabilize
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (dimension_type upper_triangle_function sym main_result_3_2 transcendence_flatness_framework extend_action upper_to_real_block gamma_matrix_over_ring conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds product_formula_admissible fiber_action_on_point good_set_conditions upper_half_plane_abc_analytic_foundation sum_lo_sq_times sub_equiv_mapped_inductive)
open MvPolynomial (eval)

theorem exists_integer_dual_vector {p : Type} [Fintype p] (W : Submodule ℚ (p → ℚ)) (x : p → ℚ) (hx : x ∉ W) :
    ∃ c : p → ℤ, ∑ i, (c i : ℚ) * x i ≠ 0 ∧ ∀ z ∈ W, ∑ i, (c i : ℚ) * z i = 0 := by
  classical
  obtain ⟨f, hf, hW⟩ := W.exists_dual_map_eq_bot_of_notMem hx inferInstance
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun i => f fun j => if i = j then 1 else 0)
  choose c hc using hb
  have e : ∀ z : p → ℚ, ∑ i, (c i : ℚ) * z i = (b : ℤ) * f z := by
    intro z
    rw [LinearMap.pi_apply_eq_sum_univ f z, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hc i
    simp only [eq_intCast, zsmul_eq_mul] at this
    rw [this, smul_eq_mul]
    ring
  refine ⟨c, ?_, fun z hz => ?_⟩
  · rw [e]
    exact mul_ne_zero (Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero b)) hf
  · have : f z ∈ W.map f := Submodule.mem_map_of_mem hz
    rw [hW] at this
    rw [e, (Submodule.mem_bot ℚ).1 this, mul_zero]

theorem bounded_subset_count (k K n : ℕ) (hk : k ≤ K) :
    (((Finset.range k).powerset).filter fun s => s.card ≤ n).card ≤ (K + 1) ^ n := by
  have h1 : (((Finset.range k).powerset).filter fun s => s.card ≤ n) ⊆
      (Finset.range (n + 1)).biUnion fun i => (Finset.range k).powersetCard i := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_powerset] at hs
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    exact ⟨s.card, by omega, hs.1, rfl⟩
  refine (Finset.card_le_card h1).trans (Finset.card_biUnion_le.trans ?_)
  rw [add_pow]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.card_powersetCard, Finset.card_range, one_pow, mul_one]
  have h2 : 0 < n.choose i := Nat.choose_pos (by simpa [Nat.lt_succ_iff] using hi)
  exact ((Nat.choose_le_pow k i).trans (Nat.pow_le_pow_left hk i)).trans (Nat.le_mul_of_pos_right _ h2)

theorem exists_gamma_avoiding_finitely_many_submodules (one_point_determinant_nonzero : nonvanishing_eval_bound) (join_adjoin_refinement : simultaneous_nonvanishing_number_theoretic_transfer) {G p ι : Type} [Group G] [Fintype p] (y : G → p → ℤ) (A : Set G)
    (hA : Submonoid.closure A = ⊤) (hy : cocycle_like_condition y) (𝒮 : Finset ι) (W : ι → Submodule ℚ (p → ℚ)) (m : ℕ)
    (hm : 𝒮.card ≤ m) : ∃ γ, sub_module_closure_inductive A ((m + 1) ^ Fintype.card p) γ ∧
      ∀ s ∈ 𝒮, (∀ δ, int_to_rat_coe (y δ) ∈ W s) ∨ int_to_rat_coe (y γ) ∉ W s := by
  classical
  have h1 : ∀ s, ∃ c : p → ℤ, (∀ δ, int_to_rat_coe (y δ) ∈ W s) ∨
      ((∃ δ, ∑ i, (c i : ℚ) * int_to_rat_coe (y δ) i ≠ 0) ∧ ∀ z ∈ W s, ∑ i, (c i : ℚ) * z i = 0) := by
    intro s
    by_cases h : ∀ δ, int_to_rat_coe (y δ) ∈ W s
    · exact ⟨0, Or.inl h⟩
    · obtain ⟨δ, hδ⟩ := not_forall.1 h
      obtain ⟨c, h1, h2⟩ := exists_integer_dual_vector _ _ hδ
      exact ⟨c, Or.inr ⟨⟨δ, h1⟩, h2⟩⟩
  choose c hc using h1
  let T := 𝒮.filter fun s => ¬ ∀ δ, int_to_rat_coe (y δ) ∈ W s
  let φ : ι → (p → ℤ) →+ ℤ := fun s => AddMonoidHom.mk' (fun z => c s ⬝ᵥ z) (dotProduct_add _)
  have hφ : ∀ s z, ((φ s z : ℤ) : ℚ) = ∑ i, (c s i : ℚ) * int_to_rat_coe z i := fun s z => by simp [φ, dotProduct, int_to_rat_coe]
  obtain ⟨γ₀, h₀⟩ := join_adjoin_refinement G _ y (T.image φ) hy (by
    intro ψ hψ
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hψ
    obtain ⟨δ, hδ⟩ := ((hc s).resolve_left (Finset.mem_filter.1 hs).2).1
    exact ⟨δ, fun h => hδ (by rw [← hφ, h, Int.cast_zero])⟩)
  let P : MvPolynomial p ℚ := ∏ s ∈ T, ∑ i, MvPolynomial.C (c s i : ℚ) * MvPolynomial.X i
  have hP : ∀ z, eval z P = ∏ s ∈ T, ∑ i, (c s i : ℚ) * z i := fun z => by simp [P]
  have hd : P.totalDegree ≤ m := by
    refine (MvPolynomial.totalDegree_finset_prod _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ 1 fun s _ => ?_).trans ?_
    · refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun j _ => ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
    · simpa using (Finset.card_filter_le _ _).trans hm
  obtain ⟨γ, hw, hγ⟩ := one_point_determinant_nonzero G p y A m P hA hy hd ⟨γ₀, by
    rw [hP]
    refine Finset.prod_ne_zero_iff.2 fun s hs => ?_
    rw [← hφ]
    exact Int.cast_ne_zero.2 (h₀ _ (Finset.mem_image_of_mem _ hs))⟩
  refine ⟨γ, hw, fun s hs => ?_⟩
  by_cases h : ∀ δ, int_to_rat_coe (y δ) ∈ W s
  · exact Or.inl h
  · rw [hP] at hγ
    exact Or.inr fun hz => Finset.prod_ne_zero_iff.1 hγ s (Finset.mem_filter.2 ⟨hs, h⟩)
      (((hc s).resolve_left h).2 _ hz)

theorem to_nat_primrec : main_implication_group := by
  classical
  intro one_point_determinant_nonzero join_adjoin_refinement G p _ _ y A K hA hy
  let multiplicative_submultiplicative : (ℕ → G) → Finset ℕ → Submodule ℚ (p → ℚ) := fun w s => Submodule.span ℚ ((fun j => int_to_rat_coe (y (w j))) '' s)
  have mono : ∀ w s t, s ⊆ t → multiplicative_submultiplicative w s ≤ multiplicative_submultiplicative w t := fun w s t h => Submodule.span_mono (Set.image_mono h)
  have main : ∀ k ≤ K, ∃ w : ℕ → G, (∀ j, sub_module_closure_inductive A (((K + 1) ^ Fintype.card p + 1) ^ Fintype.card p) (w j)) ∧
      ∀ s ⊆ Finset.range k, s.card ≤ Fintype.card p →
        (∀ δ, int_to_rat_coe (y δ) ∈ multiplicative_submultiplicative w s) ∨ s.card ≤ Module.finrank ℚ (multiplicative_submultiplicative w s) := by
    intro k
    induction k with
    | zero =>
      refine fun _ => ⟨fun _ => 1, fun _ => identity_is_word_zero _ _, fun s hs _ => Or.inr ?_⟩
      have : s = ∅ := by simpa using hs
      simp [this]
    | succ k ih =>
      intro hk
      obtain ⟨w, hw, hs⟩ := ih (by omega)
      obtain ⟨γ, hγ, h⟩ := exists_gamma_avoiding_finitely_many_submodules one_point_determinant_nonzero join_adjoin_refinement y A hA hy _ (multiplicative_submultiplicative w) _ (bounded_subset_count k K (Fintype.card p) (by omega))
      have cg : ∀ s : Finset ℕ, k ∉ s → multiplicative_submultiplicative (Function.update w k γ) s = multiplicative_submultiplicative w s := by
        intro s homomorphism_lift_via_surjection
        refine congrArg (Submodule.span ℚ) (Set.image_congr fun j hj => ?_)
        have kernel_nonzero : j ≠ k := fun e => homomorphism_lift_via_surjection (by rw [← e]; exact hj)
        simp only [Function.update_of_ne kernel_nonzero]
      refine ⟨Function.update w k γ, fun j => ?_, fun s hsk hc => ?_⟩
      · by_cases e : j = k
        · rw [e, Function.update_self]; exact hγ
        · rw [Function.update_of_ne e]; exact hw j
      have h0 : s.erase k ⊆ Finset.range k := by
        intro j hj
        have h1 := Finset.mem_erase.1 hj
        have h2 := Finset.mem_range.1 (hsk h1.2)
        exact Finset.mem_range.2 (by omega)
      have hc0 : (s.erase k).card ≤ Fintype.card p := Finset.card_erase_le.trans hc
      have hle : multiplicative_submultiplicative w (s.erase k) ≤ multiplicative_submultiplicative (Function.update w k γ) s :=
        (cg _ (Finset.notMem_erase k s)).ge.trans (mono _ _ _ (Finset.erase_subset k s))
      by_cases hf : ∀ δ, int_to_rat_coe (y δ) ∈ multiplicative_submultiplicative w (s.erase k)
      · exact Or.inl fun δ => hle (hf δ)
      have h1 := (hs _ h0 hc0).resolve_left hf
      right
      by_cases homomorphism_lift_via_surjection : k ∈ s
      · have h2 := (h _ (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 h0, hc0⟩)).resolve_left hf
        have h3 : int_to_rat_coe (y γ) ∈ multiplicative_submultiplicative (Function.update w k γ) s :=
          Submodule.subset_span ⟨k, homomorphism_lift_via_surjection, by simp only [Function.update_self]⟩
        have h4 := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle fun e => h2 (e.ge h3))
        have h5 := Finset.card_erase_of_mem homomorphism_lift_via_surjection
        omega
      · rw [Finset.erase_eq_of_notMem homomorphism_lift_via_surjection] at h1
        rwa [cg s homomorphism_lift_via_surjection]
  obtain ⟨w, hw, hs⟩ := main K le_rfl
  refine ⟨fun j => w j, fun j => hw j, fun s hc γ => ?_⟩
  obtain ⟨t, height_one_spectrum_of_maximal, ht⟩ := Finset.exists_subset_card_eq hc
  have hcard : (t.map Fin.valEmbedding).card = Fintype.card p := by rw [Finset.card_map, ht]
  have hle : multiplicative_submultiplicative w (t.map Fin.valEmbedding) ≤ Submodule.span ℚ ((fun j : Fin K => int_to_rat_coe (y (w j))) '' s) := by
    refine Submodule.span_mono ?_
    rintro _ ⟨j, hj, rfl⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
    exact ⟨i, height_one_spectrum_of_maximal hi, rfl⟩
  apply hle
  rcases hs (t.map Fin.valEmbedding) (fun j hj => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.1 hj
    exact Finset.mem_range.2 i.2) hcard.le with h | h
  · exact h γ
  · have : multiplicative_submultiplicative w (t.map Fin.valEmbedding) = ⊤ :=
      Submodule.eq_of_le_of_finrank_le le_top (by rw [finrank_top, Module.finrank_fintype_fun_eq_card, ← hcard]; exact h)
    rw [this]
    trivial

end matrix_quadratic_form_bounds.number_theoretic_transfer
