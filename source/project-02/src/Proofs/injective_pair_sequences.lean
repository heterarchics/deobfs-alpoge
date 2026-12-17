module

public import Proofs.monotone_encoding_sim

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.valuation_subring_data_reduced_basis_valuation
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.valuation_trivial

variable {J J' : Type} [Fintype J] {n b T : ℕ}

lemma lookup_returns_input {O G P C : Type} [Fintype O] {Ψ : O → Option (G × (J ⊕ P))} (h : injective_on_some Ψ) (c : O → C → F) {o : O}
    {p : G × J} (e : extract_left_preserves_total Ψ o = some p) : compose_choice Ψ c p = c o := funext fun _ => select_unique_preimage h.extract_left_preserves_total e
lemma lookup_success_implies_existence {O G P C : Type} [Fintype O] {Ψ : O → Option (G × (J ⊕ P))} {c : O → C → F} {p : G × J} {t : C}
    (e : compose_choice Ψ c p t = 1) : ∃ o, extract_left_preserves_total Ψ o = some p := count_one_implies_exists e

lemma monotone_consistency.modular_count_bound {R : Type} {e : J ≃ Fin n} {k : J → R} (h : monotone_consistency e k) (r : R) (m j : ℕ) :
    m * count_ones (fun s => k s = r ∧ (e s : ℕ) % m = j) ≤ count_ones (k · = r) + m := by
  have hi : Function.Injective fun s => (e s : ℕ) := Fin.val_injective.comp e.injective
  have := Comp.modular_count_bound (q := m) (j := j) (({s | k s = r} : Finset J).image fun s => (e s : ℕ)) (by
    simp only [mem_image, mem_filter, mem_univ, true_and]
    rintro _ ⟨s, hs, rfl⟩ _ ⟨s'', hs'', rfl⟩ i l l'
    have hi : i < n := l'.trans_lt (e s'').2
    exact ⟨e.symm ⟨i, hi⟩, (h s _ s'' (by simpa [Fin.le_def] using l) (by simpa [Fin.le_def] using l')
      (hs.trans hs''.symm)).trans hs, by simp⟩)
  rwa [filter_image, card_image_of_injective _ hi, card_image_of_injective _ hi, filter_filter, cardinality_equals_counting_function, cardinality_equals_counting_function,
    mul_comm] at this

def shift (e : J ≃ Fin n) (m : ℕ) (ι : ℕ → bool_vec T) : J ⊕ J' → bool_vec T := Sum.elim (fun s => ι (e s % m)) 0

lemma shifted_count_bound_solver_encoding_properties (e : J ≃ Fin n) {m : ℕ} (hm : 0 < m) (ι : ℕ → bool_vec T) (c : bool_vec T × J → Option (Fin b) → F)
    (k : bool_vec T → J → Option (Fin b) → F) (φ : bool_vec T → J → Option (J ⊕ J'))
    (hφ : ∀ g, row_op_closed_property (k g) (fun a => c (g, a)) (φ g)) (hk : ∀ g, monotone_consistency e (k g)) (γ : Fin b → F) (g : bool_vec T) :
    m * count_ones (fun s => compose_choice (advance_and_pair (shift e m ι) φ) c (g, s) = base_tag_true γ) ≤
      ∑ j ∈ range m, count_ones (k (g - ι j) · = base_tag_true γ) + m * m := by
  have h1 : count_ones (fun s => compose_choice (advance_and_pair (shift e m ι) φ) c (g, s) = base_tag_true γ) ≤
      ∑ j ∈ range m, count_ones fun s => k (g - ι j) s = base_tag_true γ ∧ (e s : ℕ) % m = j := by
    simp only [← cardinality_equals_counting_function]
    refine (card_le_card fun s hs => ?_).trans card_biUnion_le
    have hs := (mem_filter.1 hs).2
    obtain ⟨o, ho⟩ := lookup_success_implies_existence (option_elim_fn_iff.1 hs).1
    rw [lookup_returns_input (injective_on_some.advance_and_pair fun g => (hφ g).inj) c ho] at hs
    obtain ⟨e1, e2⟩ := step_fun_eq_some_iff.1 (extract_left_iff.1 ho)
    refine mem_biUnion.2 ⟨e s % m, mem_range.2 (Nat.mod_lt _ hm), mem_filter.2 ⟨mem_univ _, ?_, rfl⟩⟩
    rw [show g - ι (e s % m) = o.1 from (eq_sub_of_add_eq e2).symm, ← ((hφ o.1).key _ _ e1).1, hs]
  refine (Nat.mul_le_mul_left m h1).trans ?_
  rw [mul_sum]
  refine (sum_le_sum fun j _ => (hk (g - ι j)).modular_count_bound (base_tag_true γ) m j).trans (by simp [sum_add_distrib])

lemma iterated_counting_bound {G : Type} [Fintype G] [AddCommGroup G] {m₁ m₂ p : ℕ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) (ι₁ ι₂ : ℕ → G)
    (hι : ∀ i < m₁, ∀ j < m₂, ∀ i' < m₁, ∀ j' < m₂, ι₁ i + ι₂ j = ι₁ i' + ι₂ j' → i = i' ∧ j = j')
    (a₀ a₁ a₂ : G → ℕ) (e₀ : ∑ g, a₀ g ≤ p * (m₁ * m₂))
    (e₁ : ∀ g, m₁ * a₁ g ≤ ∑ i ∈ range m₁, a₀ (g - ι₁ i) + m₁ * m₁)
    (e₂ : ∀ g, m₂ * a₂ g ≤ ∑ j ∈ range m₂, a₁ (g - ι₂ j) + m₂ * m₂) (g : G) : a₂ g ≤ p + m₁ + m₂ := by
  have h3 : ∑ j ∈ range m₂, ∑ i ∈ range m₁, a₀ (g - ι₂ j - ι₁ i) ≤ ∑ g, a₀ g := by
    rw [← sum_product', ← sum_image (g := fun x : ℕ × ℕ => g - ι₂ x.1 - ι₁ x.2) fun x hx y hy e => ?_]
    · exact sum_le_sum_of_subset (subset_univ _)
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [sub_sub, sub_right_inj, add_comm (ι₂ _)] at e
    exact Prod.ext (hι _ hx.2 _ hx.1 _ hy.2 _ hy.1 e).2 (hι _ hx.2 _ hx.1 _ hy.2 _ hy.1 e).1
  have h4 := sum_le_sum fun j (_ : j ∈ range m₂) => e₁ (g - ι₂ j)
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, ← mul_sum] at h4
  refine Nat.le_of_mul_le_mul_left (c := m₁ * m₂) ?_ (Nat.mul_pos h₁ h₂)
  nlinarith [Nat.mul_le_mul_left m₁ (e₂ g)]

lemma exists_injective_pair_sequences {T₁ T₂ : ℕ} (h : T₁ + T₂ = T) : ∃ ι₁ ι₂ : ℕ → bool_vec T, ∀ i < 2 ^ T₁, ∀ j < 2 ^ T₂, ∀ i' < 2 ^ T₁,
    ∀ j' < 2 ^ T₂, ι₁ i + ι₂ j = ι₁ i' + ι₂ j' → i = i' ∧ j = j' := by
  subst h
  refine ⟨fun i => Fin.append (inv_fun_decode T₁ i) 0, fun j => Fin.append 0 (inv_fun_decode T₂ j), fun i hi j hj i' hi' j' hj' e => ⟨?_, ?_⟩⟩
  · rw [← encode_decode_roundtrip_combinatorics hi, ← encode_decode_roundtrip_combinatorics hi']
    exact congrArg fin_function_fin_equiv_combinatorics (funext fun t => by simpa using congrFun e (t.castAdd T₂))
  · rw [← encode_decode_roundtrip_combinatorics hj, ← encode_decode_roundtrip_combinatorics hj']
    exact congrArg fin_function_fin_equiv_combinatorics (funext fun t => by simpa using congrFun e (t.natAdd T₁))

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.valuation_subring_data_reduced_basis_valuation
