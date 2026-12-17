module
public import Proofs.derivation_span_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open Matrix Height bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.adelic_transcendence_setup
open Fintype (card)

section Calculus
variable {K κ ν : Type} [Field K] [CharZero K]

private theorem derivation_sum_distributes_height_bound_roth_theorem {ι : Type} (s : Finset ι) (D : ι → Derivation ℚ K K) (y : K) :
    (∑ i ∈ s, D i) y = ∑ i ∈ s, D i y := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s h ih => rw [Finset.sum_cons, Finset.sum_cons, Derivation.add_apply, ih]

private theorem derivation_list_cons_recursion (v : κ → Derivation ℚ K K) (a : κ) (ℓ : List κ) (g : K) :
    fold_derivations v (a :: ℓ) g = v a (fold_derivations v ℓ g) := rfl

private theorem iterated_derivation_perm_invariance (v : κ → Derivation ℚ K K) (boolean_component_weight : ∀ a b g, v a (v b g) = v b (v a g))
    {ℓ mirror_pair_fn : List κ} (h : ℓ.Perm mirror_pair_fn) (g : K) : fold_derivations v ℓ g = fold_derivations v mirror_pair_fn g := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [derivation_list_cons_recursion, derivation_list_cons_recursion, ih]
  | swap a b ℓ => exact boolean_component_weight b a _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem linear_combination_derivations_commute [Fintype κ] (u w : κ → Derivation ℚ K K) (F : Matrix κ κ ℚ)
    (hu : ∀ i, u i = ∑ b, F i b • w b) (hw : ∀ i k, ⁅w i, w k⁆ = 0) (a b : κ) (g : K) :
    u a (u b g) = u b (u a g) := by
  have hc : ∀ i k y, w i (w k y) = w k (w i y) := fun i k y => by
    have h := congrArg (fun D : Derivation ℚ K K => D y) (hw i k)
    simp only [Derivation.commutator_apply] at h
    exact sub_eq_zero.mp h
  simp only [hu, derivation_sum_distributes_height_bound_roth_theorem, Derivation.smul_apply, map_sum, Derivation.map_smul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [hc, mul_comm]

private theorem span_membership_via_linear_change [Fintype κ] (u w : κ → Derivation ℚ K K) (F : Matrix κ κ ℚ)
    (hu : ∀ i, u i = ∑ b, F i b • w b) (Ψ : ν → K) (ℓ : List κ) :
    fold_derivations u ℓ ∘ Ψ ∈
      Submodule.span ℚ {y | ∃ mirror_pair_fn : List κ, mirror_pair_fn.length = ℓ.length ∧ y = fold_derivations w mirror_pair_fn ∘ Ψ} := by
  induction ℓ with
  | nil => exact Submodule.subset_span ⟨[], rfl, rfl⟩
  | cons a ℓ ih =>
    let L : (ν → K) →ₗ[ℚ] (ν → K) := LinearMap.compLeft (u a).toLinearMap ν
    have hL : ∀ (y : ν → K) (l : ν), L y l = u a (y l) := fun y l => rfl
    have key : Submodule.span ℚ {y | ∃ mirror_pair_fn : List κ, mirror_pair_fn.length = ℓ.length ∧ y = fold_derivations w mirror_pair_fn ∘ Ψ} ≤
        (Submodule.span ℚ {y | ∃ mirror_pair_fn : List κ, mirror_pair_fn.length = (a :: ℓ).length ∧
          y = fold_derivations w mirror_pair_fn ∘ Ψ}).comap L := by
      rw [Submodule.span_le]
      rintro _ ⟨mirror_pair_fn, h_mem_prime_factors, rfl⟩
      have hsum : L (fold_derivations w mirror_pair_fn ∘ Ψ) = ∑ b, F a b • (fold_derivations w (b :: mirror_pair_fn) ∘ Ψ) := by
        funext l
        simp only [hL, hu, derivation_sum_distributes_height_bound_roth_theorem, Derivation.smul_apply, Finset.sum_apply, Pi.smul_apply,
          Function.comp_apply, derivation_list_cons_recursion]
      rw [SetLike.mem_coe, Submodule.mem_comap, hsum]
      exact Submodule.sum_mem _ fun b _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨b :: mirror_pair_fn, by simp [h_mem_prime_factors], rfl⟩)
    exact key ih

end Calculus

section Values
variable {K ν : Type} [Field K] (z : pointed_stalk_hom K ℚ)

private theorem val_agrees_with_phi_valuation_filtration_derivatives {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [pointed_stalk_hom.val, h]

private theorem add_preserves_val {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z (add_mem hx hy), val_agrees_with_phi_valuation_filtration_derivatives z hx, val_agrees_with_phi_valuation_filtration_derivatives z hy, ← map_add]
  rfl

private theorem valuation_preserves_multiplication_valuation_ring_hom_and_derivations {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [val_agrees_with_phi_valuation_filtration_derivatives z (mul_mem hx hy), val_agrees_with_phi_valuation_filtration_derivatives z hx, val_agrees_with_phi_valuation_filtration_derivatives z hy, ← map_mul]
  rfl

private theorem val_rational [CharZero K] (hz : bounded_height_framework.V.height_bound_framework_2.is_closed_under_inverse z) (q : ℚ) :
    (q : K) ∈ z.A ∧ z.val (q : K) = q := by
  have hd : ((q.den : ℕ) : K) ∈ z.A := natCast_mem _ _
  have h_phi_5 : z.val ((q.den : ℕ) : K) = q.den := by
    rw [val_agrees_with_phi_valuation_filtration_derivatives z hd]
    have : (⟨((q.den : ℕ) : K), hd⟩ : z.A) = ((q.den : ℕ) : z.A) := rfl
    rw [this, map_natCast]
  have hinv : ((q.den : ℕ) : K)⁻¹ ∈ z.A := hz _ hd (by rw [h_phi_5]; exact_mod_cast q.den_ne_zero)
  have hn : ((q.num : ℤ) : K) ∈ z.A := intCast_mem _ _
  have hq : (q : K) = (q.num : K) * ((q.den : ℕ) : K)⁻¹ := by rw [Rat.cast_def, div_eq_mul_inv]
  have hmem : (q : K) ∈ z.A := hq ▸ mul_mem hn hinv
  refine ⟨hmem, ?_⟩
  have hnum : z.val ((q.num : ℤ) : K) = q.num := by
    rw [val_agrees_with_phi_valuation_filtration_derivatives z hn]
    have : (⟨((q.num : ℤ) : K), hn⟩ : z.A) = ((q.num : ℤ) : z.A) := rfl
    rw [this, map_intCast]
  have H_product_rule : (q : K) * ((q.den : ℕ) : K) = ((q.num : ℤ) : K) := by
    exact_mod_cast Rat.mul_den_eq_num q
  have h := valuation_preserves_multiplication_valuation_ring_hom_and_derivations z hmem hd
  rw [H_product_rule, hnum, h_phi_5] at h
  have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  rw [eq_div_iff hden |>.mpr h.symm, Rat.num_div_den]

private theorem val_preserves_span_membership [CharZero K] (hz : bounded_height_framework.V.height_bound_framework_2.is_closed_under_inverse z) (S : Set (ν → K))
    (hS : ∀ y ∈ S, ∀ l, y l ∈ z.A)
    {y : ν → K} (hy : y ∈ Submodule.span ℚ S) :
    (∀ l, y l ∈ z.A) ∧ z.val ∘ y ∈ Submodule.span ℚ ((fun x => z.val ∘ x) '' S) := by
  induction hy using Submodule.span_induction with
  | mem x hx => exact ⟨hS x hx, Submodule.subset_span ⟨x, hx, rfl⟩⟩
  | zero =>
    refine ⟨fun _ => zero_mem _, ?_⟩
    convert Submodule.zero_mem _ using 1
    funext l
    simp only [Function.comp_apply, Pi.zero_apply]
    rw [val_agrees_with_phi_valuation_filtration_derivatives z (zero_mem _)]
    exact map_zero z.φ
  | add x y _ _ hx hy =>
    refine ⟨fun l => add_mem (hx.1 l) (hy.1 l), ?_⟩
    convert Submodule.add_mem _ hx.2 hy.2 using 1
    funext l
    simp only [Function.comp_apply, Pi.add_apply]
    exact add_preserves_val z (hx.1 l) (hy.1 l)
  | smul q x _ hx =>
    obtain ⟨hq, h_val_pos⟩ := val_rational z hz q
    refine ⟨fun l => ?_, ?_⟩
    · rw [Pi.smul_apply, Rat.smul_def]
      exact mul_mem hq (hx.1 l)
    · convert Submodule.smul_mem _ q hx.2 using 1
      funext l
      simp only [Function.comp_apply, Pi.smul_apply, Rat.smul_def, smul_eq_mul]
      rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations z hq (hx.1 l), h_val_pos]

private theorem span_inclusion_under_linear_derivation_change {κ : Type} [CharZero K] [Fintype κ] (hz : bounded_height_framework.V.height_bound_framework_2.is_closed_under_inverse z)
    (u w : κ → Derivation ℚ K K) (F : Matrix κ κ ℚ) (hu : ∀ i, u i = ∑ b, F i b • w b) (Ψ : ν → K)
    (k : ℕ)
    (hA : ∀ ℓ : List κ, ℓ.length < k → ∀ l, fold_derivations w ℓ (Ψ l) ∈ z.A) :
    (∀ ℓ : List κ, ℓ.length < k → ∀ l, fold_derivations u ℓ (Ψ l) ∈ z.A) ∧
      Submodule.span ℚ {x | ∃ ℓ : List κ, ℓ.length < k ∧ x = z.val ∘ fold_derivations u ℓ ∘ Ψ} ≤
        Submodule.span ℚ {x | ∃ ℓ : List κ, ℓ.length < k ∧ x = z.val ∘ fold_derivations w ℓ ∘ Ψ} := by
  have hS : ∀ y ∈ {y | ∃ mirror_pair_fn : List κ, mirror_pair_fn.length < k ∧ y = fold_derivations w mirror_pair_fn ∘ Ψ}, ∀ l, y l ∈ z.A := by
    rintro _ ⟨mirror_pair_fn, h_mem_prime_factors, rfl⟩ l
    exact hA mirror_pair_fn h_mem_prime_factors l
  have hmem : ∀ ℓ : List κ, ℓ.length < k →
      fold_derivations u ℓ ∘ Ψ ∈
        Submodule.span ℚ {y | ∃ mirror_pair_fn : List κ, mirror_pair_fn.length < k ∧ y = fold_derivations w mirror_pair_fn ∘ Ψ} :=
    fun ℓ hℓ => Submodule.span_mono (fun y hy => by
      obtain ⟨mirror_pair_fn, h, hy⟩ := hy
      exact ⟨mirror_pair_fn, h ▸ hℓ, hy⟩) (span_membership_via_linear_change u w F hu Ψ ℓ)
  refine ⟨fun ℓ hℓ l => (val_preserves_span_membership z hz _ hS (hmem ℓ hℓ)).1 l, ?_⟩
  rw [Submodule.span_le]
  rintro _ ⟨ℓ, hℓ, rfl⟩
  refine Submodule.span_mono ?_ (val_preserves_span_membership z hz _ hS (hmem ℓ hℓ)).2
  rintro _ ⟨y, ⟨mirror_pair_fn, h_mem_prime_factors, rfl⟩, rfl⟩
  exact ⟨mirror_pair_fn, h_mem_prime_factors, rfl⟩

end Values

private theorem list_length_bound_from_distinct_permutations {κ : Type} [Fintype κ] {m : ℕ} (t : Fin m → List κ)
    (ht : ∀ i k, (t i).Perm (t k) → i = k) (j₀ : ℕ) :
    (m - j₀ ^ card κ) * j₀ ≤ ∑ i, (t i).length := by
  classical
  have hS : (Finset.univ.filter fun i => (t i).length < j₀).card ≤ j₀ ^ card κ := by
    have hcard : (Fintype.piFinset fun _ : κ => Finset.range j₀).card = j₀ ^ card κ := by simp
    rw [← hcard]
    refine Finset.card_le_card_of_injOn (fun i c => (t i).count c) ?_ ?_
    · intro i hi
      have hi' := (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      exact fun c => Finset.mem_range.2 (List.count_le_length.trans_lt hi')
    · intro i _ k _ hik
      exact ht i k (List.perm_iff_count.2 fun c => congrFun hik c)
  have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (fun i => (t i).length < j₀)
  simp only [Finset.card_univ, Fintype.card_fin] at hsplit
  have h1 : (Finset.univ.filter fun i => ¬ (t i).length < j₀).card • j₀ ≤
      ∑ i ∈ Finset.univ.filter (fun i => ¬ (t i).length < j₀), (t i).length :=
    Finset.card_nsmul_le_sum _ _ _ fun i hi => by simpa using (Finset.mem_filter.1 hi).2
  have h2 : ∑ i ∈ Finset.univ.filter (fun i => ¬ (t i).length < j₀), (t i).length ≤
      ∑ i, (t i).length :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.zero_le _
  rw [smul_eq_mul] at h1
  calc (m - j₀ ^ card κ) * j₀ ≤ (Finset.univ.filter fun i => ¬ (t i).length < j₀).card * j₀ :=
        Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := h1.trans h2

theorem derivation_height_bound_main : implication_chain_derivation_height := by
  intro h_le_hi adjoin_le_sup 𝒢 j ι κ ν _ _ _ _ f v Ψ ε hf hΨ hC hε hcomm hψ hSB
  obtain ⟨E, hE, hball⟩ := hSB
  obtain ⟨ring_of_integers_equiv_primitive_recursive_computability, h_deriv_eq_sum⟩ : ∃ ring_of_integers_equiv_primitive_recursive_computability : κ → Derivation ℚ 𝒢.K 𝒢.K, ∀ i, ring_of_integers_equiv_primitive_recursive_computability i = ∑ b, E i b • v b :=
    ⟨_, fun _ => rfl⟩
  have hcast : (fun i => ∑ b, (E i b : 𝒢.K) • v b) = ring_of_integers_equiv_primitive_recursive_computability := by
    funext i
    rw [h_deriv_eq_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ext y
    simp [Derivation.smul_apply, Rat.smul_def]
  have hinv : E⁻¹ * E = 1 := Matrix.nonsing_inv_mul E (isUnit_iff_ne_zero.2 hE)
  have h_theta_transformations_2 : ∀ b, v b = ∑ i, E⁻¹ b i • ring_of_integers_equiv_primitive_recursive_computability i := by
    intro b
    simp only [h_deriv_eq_sum, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, ← Matrix.mul_apply, hinv, Matrix.one_apply, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hS : ∀ k ≤ j + 1, 𝒢.germ_rational_submodule v Ψ k =
      Submodule.span ℚ {x | ∃ ℓ : List κ, ℓ.length < k ∧ x = 𝒢.z.val ∘ fold_derivations ring_of_integers_equiv_primitive_recursive_computability ℓ ∘ Ψ} := by
    intro k hk
    have integral_sq_bound : ∀ ℓ : List κ, ℓ.length < k → ∀ l, fold_derivations v ℓ (Ψ l) ∈ 𝒢.z.A :=
      fun ℓ h l => hΨ ℓ (by omega) l
    have h1 := span_inclusion_under_linear_derivation_change 𝒢.z 𝒢.isLocal ring_of_integers_equiv_primitive_recursive_computability v E h_deriv_eq_sum Ψ k integral_sq_bound
    have h2 := (span_inclusion_under_linear_derivation_change 𝒢.z 𝒢.isLocal v ring_of_integers_equiv_primitive_recursive_computability E⁻¹ h_theta_transformations_2 Ψ k h1.1).2
    exact le_antisymm h2 h1.2
  have h_zero_locus_prop : ∀ k, (fun ℓ : List κ => 𝒢.z.val ∘ fold_derivations ring_of_integers_equiv_primitive_recursive_computability ℓ ∘ Ψ) '' {t' | t'.length < k} =
      {y | ∃ ℓ : List κ, ℓ.length < k ∧ y = 𝒢.z.val ∘ fold_derivations ring_of_integers_equiv_primitive_recursive_computability ℓ ∘ Ψ} := by
    intro k
    ext y
    constructor
    · rintro ⟨ℓ, hℓ, rfl⟩
      exact ⟨ℓ, hℓ, rfl⟩
    · rintro ⟨ℓ, hℓ, rfl⟩
      exact ⟨ℓ, hℓ, rfl⟩
  have hν : 0 < card ν := by
    rcases isEmpty_or_nonempty ν with h | h
    · exact absurd (funext fun l => isEmptyElim l) hψ
    · exact Fintype.card_pos
  have hδ : (0 : ℝ) < card ν * ε := mul_pos (by exact_mod_cast hν) hε
  obtain ⟨m, t, -, hli, h_deformation, exists_orthogonal_nilpotent_element⟩ := adjoin_le_sup ν (List κ) (fun ℓ => 𝒢.z.val ∘ fold_derivations ring_of_integers_equiv_primitive_recursive_computability ℓ ∘ Ψ)
    List.length (j + 1) (𝒢.z.val ∘ Ψ) (card ν * ε) hψ hδ (fun w M hM ℓ hℓ => by
      obtain ⟨y, hy, hyb⟩ := h_le_hi 𝒢 j ι κ ν f v Ψ E w ε M hf hΨ hC hε.le (hball w) hM ℓ (by omega)
      rw [hcast, hS _ (by omega), ← h_zero_locus_prop] at hy
      exact ⟨y, hy, hyb⟩)
  have h_b_prime : Submodule.span ℚ (Set.range ((fun ℓ => 𝒢.z.val ∘ fold_derivations ring_of_integers_equiv_primitive_recursive_computability ℓ ∘ Ψ) ∘ t)) =
      𝒢.germ_rational_submodule v Ψ (j + 1) := by
    rw [h_deformation, h_zero_locus_prop, hS _ le_rfl]
  have hm : Module.finrank ℚ (𝒢.germ_rational_submodule v Ψ (j + 1)) = m := by
    rw [← h_b_prime, finrank_span_eq_card hli, Fintype.card_fin]
  have h_commute : ∀ a b g, ring_of_integers_equiv_primitive_recursive_computability a (ring_of_integers_equiv_primitive_recursive_computability b g) = ring_of_integers_equiv_primitive_recursive_computability b (ring_of_integers_equiv_primitive_recursive_computability a g) := linear_combination_derivations_commute ring_of_integers_equiv_primitive_recursive_computability v E h_deriv_eq_sum hcomm
  have ht : ∀ i k, (t i).Perm (t k) → i = k := by
    intro i k hik
    refine hli.injective ?_
    funext l
    simp only [Function.comp_apply]
    rw [iterated_derivation_perm_invariance ring_of_integers_equiv_primitive_recursive_computability h_commute hik]
  dsimp only
  rw [hm]
  exact ⟨∑ i, (t i).length, list_length_bound_from_distinct_permutations t ht, m,
    Matrix.of ((fun ℓ => 𝒢.z.val ∘ fold_derivations ring_of_integers_equiv_primitive_recursive_computability ℓ ∘ Ψ) ∘ t), hli, h_b_prime, exists_orthogonal_nilpotent_element⟩

end bounded_height_framework.V.height_bound_roth_theorem
