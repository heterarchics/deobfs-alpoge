module

public import Proofs.graded_action_equivariance

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension.swap_pair_encoding_permutation

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

open Classical in
def transposition_swap (D : Finset pair_index_type_entropy_decomposition_determinant) (c k m : ℕ) : ℕ :=
  if (k, m) ∈ D then Nat.pair c m
  else if (Nat.unpair m).1 = c ∧ (k, (Nat.unpair m).2) ∈ D then (Nat.unpair m).2 else m

theorem pair_c_m_not_in_D {D : Finset pair_index_type_entropy_decomposition_determinant} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) (k m : ℕ) :
    (k, Nat.pair c m) ∉ D := fun hm =>
  absurd (hc _ hm) (not_lt.2 (Nat.left_le_pair c m))

theorem transposition_on_J {D : Finset pair_index_type_entropy_decomposition_determinant} {c k m : ℕ} (h : (k, m) ∈ D) : transposition_swap D c k m = Nat.pair c m := by
  simp [transposition_swap, h]

theorem swap_pair_encoding_inverse {D : Finset pair_index_type_entropy_decomposition_determinant} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) {k m : ℕ} (h : (k, m) ∈ D) :
    transposition_swap D c k (Nat.pair c m) = m := by
  simp [transposition_swap, pair_c_m_not_in_D hc k m, h]

theorem swap_pair_encoding_identity {D : Finset pair_index_type_entropy_decomposition_determinant} {c k m : ℕ} (h1 : (k, m) ∉ D)
    (h2 : ¬((Nat.unpair m).1 = c ∧ (k, (Nat.unpair m).2) ∈ D)) : transposition_swap D c k m = m := by
  unfold transposition_swap
  rw [ite_cond_eq_false _ _ (eq_false h1), ite_cond_eq_false _ _ (eq_false h2)]

theorem swap_pair_encoding_involutive {D : Finset pair_index_type_entropy_decomposition_determinant} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) (k : ℕ) :
    Function.Involutive (transposition_swap D c k) := by
  intro m
  by_cases hm : (k, m) ∈ D
  · rw [transposition_on_J hm, swap_pair_encoding_inverse hc hm]
  · by_cases h2 : (Nat.unpair m).1 = c ∧ (k, (Nat.unpair m).2) ∈ D
    · have hm' : m = Nat.pair c (Nat.unpair m).2 := by rw [← h2.1, Nat.pair_unpair]
      rw [hm', swap_pair_encoding_inverse hc h2.2, transposition_on_J h2.2]
    · rw [swap_pair_encoding_identity hm h2, swap_pair_encoding_identity hm h2]

def swap_pair_perm {D : Finset pair_index_type_entropy_decomposition_determinant} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) (k : ℕ) : Equiv.Perm ℕ :=
  Function.Involutive.toPerm _ (swap_pair_encoding_involutive hc k)

theorem swap_pair_perm_involutive_on_pairs {D : Finset pair_index_type_entropy_decomposition_determinant} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) (n : pair_index_type_entropy_decomposition_determinant) :
    apply_perm_at_index (swap_pair_perm hc) (apply_perm_at_index (swap_pair_perm hc) n) = n := by
  simp only [apply_perm_at_index, swap_pair_perm, Function.Involutive.coe_toPerm]
  rw [swap_pair_encoding_involutive hc n.1 n.2]
  rfl

theorem swap_pair_perm_on_D {D : Finset pair_index_type_entropy_decomposition_determinant} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) {n : pair_index_type_entropy_decomposition_determinant} (hn : n ∈ D) :
    apply_perm_at_index (swap_pair_perm hc) n = pair_index_type_entropy_decomposition_determinant.pair_shift c n := by
  simp only [apply_perm_at_index, swap_pair_perm, Function.Involutive.coe_toPerm, pair_index_type_entropy_decomposition_determinant.pair_shift]
  rw [transposition_on_J (show (n.1, n.2) ∈ D from hn)]

theorem swap_pair_perm_image_eq {D : Finset pair_index_type_entropy_decomposition_determinant} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) :
    D.image (apply_perm_at_index (swap_pair_perm hc)) = D.image (pair_index_type_entropy_decomposition_determinant.pair_shift c) :=
  Finset.image_congr fun _ hn => swap_pair_perm_on_D hc hn

theorem swap_pair_perm_fixes_outside {D : Finset pair_index_type_entropy_decomposition_determinant} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) {n : pair_index_type_entropy_decomposition_determinant} (hn : n ∉ D)
    (hn' : n ∉ D.image (pair_index_type_entropy_decomposition_determinant.pair_shift c)) : apply_perm_at_index (swap_pair_perm hc) n = n := by
  simp only [apply_perm_at_index, swap_pair_perm, Function.Involutive.coe_toPerm]
  rw [swap_pair_encoding_identity (show (n.1, n.2) ∉ D from hn)]
  · rfl
  rintro ⟨h1, h2⟩
  apply hn'
  refine Finset.mem_image.2 ⟨(n.1, (Nat.unpair n.2).2), h2, ?_⟩
  simp only [pair_index_type_entropy_decomposition_determinant.pair_shift]
  rw [← h1, Nat.pair_unpair]
  rfl

theorem size_preservation_under_truncation {D : Finset pair_index_type_entropy_decomposition_determinant} {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) (n : pair_index_type_entropy_decomposition_determinant) :
    class_with_size_at_least_two.size (apply_perm_at_index (swap_pair_perm hc) n) = class_with_size_at_least_two.size n := rfl

theorem exists_permutation_disjoint_image (D : Finset pair_index_type_entropy_decomposition_determinant) {c : ℕ} (hc : ∀ n ∈ D, n.2 < c) :
    ∃ σ : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant, related_by_perm_on_finset σ D (D.image (pair_index_type_entropy_decomposition_determinant.pair_shift c)) := by
  let e : Equiv.Perm pair_index_type_entropy_decomposition_determinant := Function.Involutive.toPerm _ (swap_pair_perm_involutive_on_pairs hc)
  obtain ⟨g, h_bound_instance, hg, -⟩ := size_preserving_perm_gives_renaming e (fun n => size_preservation_under_truncation hc n)
    (D ∪ D.image (pair_index_type_entropy_decomposition_determinant.pair_shift c)) (fun n hn => by
      simp only [Finset.mem_union, not_or] at hn
      exact swap_pair_perm_fixes_outside hc hn.1 hn.2)
  have h_estimate : g = perm_of_family_perms (swap_pair_perm hc) := by
    ext ω n
    have key := hg ω (e n)
    have hee : e (e n) = n := swap_pair_perm_involutive_on_pairs hc n
    rw [hee] at key
    rw [key]
    simp only [perm_of_family_perms, Equiv.coe_fn_mk, swap_pair_perm]
    rfl
  refine ⟨⟨g, ⟨_, h_bound_instance⟩⟩, swap_pair_perm hc, h_estimate, swap_pair_perm_involutive_on_pairs hc, swap_pair_perm_image_eq hc, ?_⟩
  intro n hn hn'
  exact swap_pair_perm_fixes_outside hc hn hn'

end spectral_character_approximation.matroid_extension.swap_pair_encoding_permutation
