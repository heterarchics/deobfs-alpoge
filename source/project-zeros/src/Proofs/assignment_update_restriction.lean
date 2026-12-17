module
public import Proofs.convex_cone_partial_sums

@[expose] public section

open scoped BigOperators
noncomputable section
namespace spectral_character_approximation.matrix_word_data.renaming_permutation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

abbrev indexed_finite_family (I : Finset pair_index_type_entropy_decomposition_determinant) : Type := (n : I) → Fin (class_with_size_at_least_two.size (n : pair_index_type_entropy_decomposition_determinant))

theorem agree_outside_finset {S : Finset pair_index_type_entropy_decomposition_determinant} {ω ω' : product_finite_type} : (sqrt_2 S) ω ω' ↔ ∀ n ∉ S, ω n = ω' n := by
  constructor
  · intro h n hn
    exact congrFun (show (fun m : {m // m ∉ S} => ω m) = fun m : {m // m ∉ S} => ω' m from h) ⟨n, hn⟩
  · intro h
    show (fun m : {m // m ∉ S} => ω m) = fun m : {m // m ∉ S} => ω' m
    funext m
    exact h m.1 m.2

theorem agree_on_finset {S : Finset pair_index_type_entropy_decomposition_determinant} {ω ω' : product_finite_type} : (rescaled_eta S) ω ω' ↔ ∀ n ∈ S, ω n = ω' n := by
  constructor
  · intro h n hn
    exact congrFun (show (fun m : S => ω m) = fun m : S => ω' m from h) ⟨n, hn⟩
  · intro h
    show (fun m : S => ω m) = fun m : S => ω' m
    funext m
    exact h m.1 m.2

theorem renaming_from_conditions {g : Equiv.Perm product_finite_type} {S : Finset pair_index_type_entropy_decomposition_determinant} (h₁ : ∀ ω, ∀ n ∉ S, g ω n = ω n)
    (h₂ : ∀ ω ω', (∀ n ∈ S, ω n = ω' n) → ∀ n ∈ S, g ω n = g ω' n) : Renaming g S :=
  ⟨fun ω => agree_outside_finset.2 (h₁ ω), fun ω ω' h => agree_on_finset.2 (h₂ ω ω' (agree_on_finset.1 h))⟩

def fin_sum_concat (I : Finset pair_index_type_entropy_decomposition_determinant) (ω : product_finite_type) (x : indexed_finite_family I) : product_finite_type := fun n => if h : n ∈ I then x ⟨n, h⟩ else ω n

theorem update_with_restriction_is_identity (I : Finset pair_index_type_entropy_decomposition_determinant) (ω : product_finite_type) : fin_sum_concat I ω (coordinate_projection_probabilistic_independence_bounds I ω) = ω := by
  funext n
  unfold fin_sum_concat coordinate_projection_probabilistic_independence_bounds
  split_ifs <;> rfl

theorem restriction_inverts_update (I : Finset pair_index_type_entropy_decomposition_determinant) (ω : product_finite_type) (x : indexed_finite_family I) : coordinate_projection_probabilistic_independence_bounds I (fin_sum_concat I ω x) = x := by
  funext n
  simp [fin_sum_concat, coordinate_projection_probabilistic_independence_bounds, n.2]

theorem update_outside_unchanged {I : Finset pair_index_type_entropy_decomposition_determinant} (ω : product_finite_type) (x : indexed_finite_family I) {n : pair_index_type_entropy_decomposition_determinant} (h : n ∉ I) : fin_sum_concat I ω x n = ω n := by
  simp [fin_sum_concat, h]

theorem update_inside_gives_new_value {I : Finset pair_index_type_entropy_decomposition_determinant} (ω : product_finite_type) (x : indexed_finite_family I) {n : pair_index_type_entropy_decomposition_determinant} (h : n ∈ I) : fin_sum_concat I ω x n = x ⟨n, h⟩ := by
  simp [fin_sum_concat, h]

theorem nested_update_simplification (I : Finset pair_index_type_entropy_decomposition_determinant) (ω : product_finite_type) (x y : indexed_finite_family I) : fin_sum_concat I (fin_sum_concat I ω x) y = fin_sum_concat I ω y := by
  funext n
  unfold fin_sum_concat
  split_ifs <;> rfl

def twisted_gl_map (I : Finset pair_index_type_entropy_decomposition_determinant) (Φ : product_finite_type → Equiv.Perm (indexed_finite_family I))
    (hΦ : ∀ ω ω', (∀ n ∉ I, ω n = ω' n) → Φ ω = Φ ω') : Equiv.Perm product_finite_type where
  toFun ω := fin_sum_concat I ω (Φ ω (coordinate_projection_probabilistic_independence_bounds I ω))
  invFun ω := fin_sum_concat I ω ((Φ ω).symm (coordinate_projection_probabilistic_independence_bounds I ω))
  left_inv ω := by
    have h : Φ (fin_sum_concat I ω (Φ ω (coordinate_projection_probabilistic_independence_bounds I ω))) = Φ ω := hΦ _ _ fun n hn => update_outside_unchanged _ _ hn
    simp only [h, restriction_inverts_update, Equiv.symm_apply_apply, nested_update_simplification, update_with_restriction_is_identity]
  right_inv ω := by
    have h : Φ (fin_sum_concat I ω ((Φ ω).symm (coordinate_projection_probabilistic_independence_bounds I ω))) = Φ ω := hΦ _ _ fun n hn => update_outside_unchanged _ _ hn
    simp only [h, restriction_inverts_update, Equiv.apply_symm_apply, nested_update_simplification, update_with_restriction_is_identity]

section Twist

variable {I : Finset pair_index_type_entropy_decomposition_determinant} {Φ : product_finite_type → Equiv.Perm (indexed_finite_family I)} {hΦ : ∀ ω ω', (∀ n ∉ I, ω n = ω' n) → Φ ω = Φ ω'}

theorem renaming_apply_renaming_permutation (ω : product_finite_type) : twisted_gl_map I Φ hΦ ω = fin_sum_concat I ω (Φ ω (coordinate_projection_probabilistic_independence_bounds I ω)) := rfl

theorem renaming_symm_apply (ω : product_finite_type) : (twisted_gl_map I Φ hΦ).symm ω = fin_sum_concat I ω ((Φ ω).symm (coordinate_projection_probabilistic_independence_bounds I ω)) := rfl

theorem renaming_is_renaming {S : Finset pair_index_type_entropy_decomposition_determinant} (hIS : I ⊆ S) (hS : ∀ ω ω', (∀ n ∈ S, ω n = ω' n) → Φ ω = Φ ω') :
    Renaming (twisted_gl_map I Φ hΦ) S := by
  refine renaming_from_conditions (fun ω n hn => update_outside_unchanged _ _ fun h => hn (hIS h)) fun ω ω' h n hn => ?_
  rw [renaming_apply_renaming_permutation, renaming_apply_renaming_permutation, hS ω ω' h]
  have hx : coordinate_projection_probabilistic_independence_bounds I ω = coordinate_projection_probabilistic_independence_bounds I ω' := funext fun m => h m.1 (hIS m.2)
  rw [hx]
  by_cases hn' : n ∈ I
  · rw [update_inside_gives_new_value _ _ hn', update_inside_gives_new_value _ _ hn']
  · rw [update_outside_unchanged _ _ hn', update_outside_unchanged _ _ hn', h n hn]

end Twist

def mk_renaming_perm (D : Finset pair_index_type_entropy_decomposition_determinant) (σ : product_finite_type → (n : pair_index_type_entropy_decomposition_determinant) → Equiv.Perm (Fin (class_with_size_at_least_two.size n)))
    (hD : ∀ ω n, n ∉ D → σ ω n = 1) (hσ : ∀ ω ω', (∀ n ∉ D, ω n = ω' n) → σ ω = σ ω') : Equiv.Perm product_finite_type where
  toFun ω n := σ ω n (ω n)
  invFun ω n := (σ ω n).symm (ω n)
  left_inv ω := by
    have h : σ (fun n => σ ω n (ω n)) = σ ω := hσ _ _ fun n hn => by rw [hD ω n hn]; rfl
    funext n
    simp only [h, Equiv.symm_apply_apply]
  right_inv ω := by
    have h : σ (fun n => (σ ω n).symm (ω n)) = σ ω := hσ _ _ fun n hn => by rw [hD ω n hn]; rfl
    funext n
    simp only [h, Equiv.apply_symm_apply]

section idempotent_decomposition_properties

variable {D : Finset pair_index_type_entropy_decomposition_determinant} {σ : product_finite_type → (n : pair_index_type_entropy_decomposition_determinant) → Equiv.Perm (Fin (class_with_size_at_least_two.size n))}
  {hD : ∀ ω n, n ∉ D → σ ω n = 1} {hσ : ∀ ω ω', (∀ n ∉ D, ω n = ω' n) → σ ω = σ ω'}

theorem mk_renaming_perm_apply (ω : product_finite_type) (n : pair_index_type_entropy_decomposition_determinant) : mk_renaming_perm D σ hD hσ ω n = σ ω n (ω n) := rfl

theorem mk_renaming_perm_symm_apply (ω : product_finite_type) (n : pair_index_type_entropy_decomposition_determinant) : (mk_renaming_perm D σ hD hσ).symm ω n = (σ ω n).symm (ω n) := rfl

theorem mk_renaming_perm_trivial_outside (ω : product_finite_type) {n : pair_index_type_entropy_decomposition_determinant} (hn : n ∉ D) : mk_renaming_perm D σ hD hσ ω n = ω n := by
  rw [mk_renaming_perm_apply, hD ω n hn]
  rfl

theorem mk_renaming_perm_symm_trivial_outside (ω : product_finite_type) {n : pair_index_type_entropy_decomposition_determinant} (hn : n ∉ D) : (mk_renaming_perm D σ hD hσ).symm ω n = ω n := by
  rw [mk_renaming_perm_symm_apply, hD ω n hn]
  rfl

theorem mk_renaming_perm_is_renaming {S : Finset pair_index_type_entropy_decomposition_determinant} (h_last_hyp_2 : D ⊆ S) (hS : ∀ ω ω', (∀ n ∈ S, ω n = ω' n) → σ ω = σ ω') :
    Renaming (mk_renaming_perm D σ hD hσ) S := by
  refine renaming_from_conditions (fun ω n hn => mk_renaming_perm_trivial_outside ω fun h => hn (h_last_hyp_2 h)) fun ω ω' h n hn => ?_
  rw [mk_renaming_perm_apply, mk_renaming_perm_apply, hS ω ω' h, h n hn]

end idempotent_decomposition_properties

end spectral_character_approximation.matrix_word_data.renaming_permutation
