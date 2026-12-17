module
public import Proofs.modular_independence

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace upper_half_plane_fundamental_lemmas

lemma add_integer_multiple_preserves_property {w w' : ℍ → ℂ} (hw : has_q_expansion_meromorphic w)
    (hw' : has_q_expansion_meromorphic w') (t : ℕ) :
    has_q_expansion_meromorphic fun τ => w τ + t * w' τ := by
  obtain ⟨u, b, hu, hwu, hb⟩ := hw
  obtain ⟨u', b', hu', h_u_prime_prop, hb'⟩ := hw'
  refine ⟨fun q => u q + t * u' q, fun n => b n + t * b' n, ?_, fun τ => by simp [hwu, h_u_prime_prop], ?_⟩
  · exact hu.add ((MeromorphicOn.const (t : ℂ)).mul hu')
  · filter_upwards [hb, hb'] with q h h'
    convert h.add (h'.mul_left (t : ℂ)) using 1
    funext n
    push_cast
    ring

lemma exists_injective_linear_combination_upper_half_plane_fundamental_lemmas {ι : Type*} [Finite ι] (a b : ι → ℂ)
    (h : ∀ i j, a i = a j → b i = b j → i = j) :
    ∃ t : ℕ, Function.Injective fun i => a i + t * b i := by
  set S : Set ℕ := ⋃ i, ⋃ j, ⋃ (_ : i ≠ j), {t : ℕ | a i + t * b i = a j + t * b j} with h_s_def_3
  have hS : S.Finite := by
    refine Set.finite_iUnion fun i => Set.finite_iUnion fun j => Set.finite_iUnion fun hij => ?_
    refine Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ => ?_
    simp only [Set.mem_ofPred_eq] at ht₁ ht₂
    by_cases hb : b i = b j
    · exact absurd (h i j (by rw [hb] at ht₁; simpa using ht₁) hb) hij
    · have hc : (t₁ : ℂ) = t₂ := by
        apply mul_right_cancel₀ (sub_ne_zero.mpr hb)
        linear_combination ht₁ - ht₂
      exact_mod_cast hc
  obtain ⟨t, ht⟩ := Set.Finite.exists_notMem hS
  refine ⟨t, fun i j hij => ?_⟩
  by_contra kernel_nonzero
  exact ht (by simp only [h_s_def_3, Set.mem_iUnion, Set.mem_ofPred_eq]; exact ⟨i, j, kernel_nonzero, hij⟩)

lemma upper_half_plane_uncountable : ¬ (Set.univ : Set ℍ).Countable := by
  intro h
  have : Countable ℍ := Set.countable_univ_iff.mp h
  have hinj : Function.Injective fun x : ℝ => (⟨x + Complex.I, by simp⟩ : ℍ) := by
    intro x y hxy
    simpa using congrArg (fun z : ℍ => (z : ℂ).re) hxy
  exact Cardinal.not_countable_real (Set.countable_univ_iff.mpr hinj.countable)

end upper_half_plane_fundamental_lemmas

open upper_half_plane_fundamental_lemmas in
theorem main_fiber_bound_implies_separating_bound : upper_half_plane_fundamental_lemmas := by
  rintro ⟨C, hC⟩
  refine ⟨C, fun M w w' hM hw hw' hinv hinv' ι _ γ hsep => ?_⟩
  set B : Set ℍ := ⋃ i, ⋃ j, ⋃ (_ : i ≠ j),
    {τ | w (γ i • τ) = w (γ j • τ) ∧ w' (γ i • τ) = w' (γ j • τ)} with b_def
  have hB : B.Countable := Set.countable_iUnion fun i => Set.countable_iUnion fun j =>
    Set.countable_iUnion fun hij => hsep i j hij
  obtain ⟨t, ht⟩ : ∃ t : ℕ,
      ¬ {τ : ℍ | Function.Injective fun i => w (γ i • τ) + t * w' (γ i • τ)}.Countable := by
    by_contra! cubic_diophantine_bound_for_helper_fn
    refine upper_half_plane_uncountable ((hB.union (Set.countable_iUnion cubic_diophantine_bound_for_helper_fn)).mono fun τ _ => ?_)
    by_cases hτ : τ ∈ B
    · exact Or.inl hτ
    · obtain ⟨t, ht⟩ := exists_injective_linear_combination_upper_half_plane_fundamental_lemmas (fun i => w (γ i • τ))
        (fun i => w' (γ i • τ)) fun i j h h' => by
          by_contra hij
          exact hτ (by simp only [b_def, Set.mem_iUnion, Set.mem_ofPred_eq]; exact ⟨i, j, hij, h, h'⟩)
      exact Or.inr (Set.mem_iUnion.2 ⟨t, ht⟩)
  let e := Fintype.equivFin ι
  refine hC M (fun τ => w τ + t * w' τ) hM (add_integer_multiple_preserves_property hw hw' t)
    (fun τ => by simp only [hinv, hinv']) (Fintype.card ι) (fun k => γ (e.symm k)) fun hc => ht ?_
  exact hc.mono fun τ hτ => (e.symm.injective_comp _).mpr hτ

end valuation_height_bounds_4
