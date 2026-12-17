module

public import Proofs.weighted_valuation_transfer
public import Proofs.scheme_evaluation_construction
import Proofs.single_term_polynomials
import Proofs.height_log_correction

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.height_pairing_valuation_bounds
open embedding_scheme_construction
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ} {I : Finset Nat_index_type} {j : ℕ}
  (φ : valuation_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E))

abbrev local_height_pairing (φ : valuation_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E)) (s : zeta_function_structure Nat_index_type ρ κ) (I : Finset Nat_index_type) (j : ℕ) : ℝ :=
  φ.sup_valuation_ratio (pairing_map s I E j) (beta_minus_scaled_x_function s I E j)

theorem existence_of_approximate_point_with_bound {s : zeta_function_structure Nat_index_type ρ κ} (h : s.v ≠ 0) (hj : #I ≤ j) : ∃ u, (scheme_auxiliary_construction s I E j).c u ≠ 0 := by
  obtain ⟨r, hr⟩ := Function.ne_iff.1 h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hr
  exact ⟨(r, i, (evaluation_continuity_factorization.nonempty_when_card_le_j hj).some), Int.cast_ne_zero.2 hi⟩

theorem constructed_vector_nonzero {s : zeta_function_structure Nat_index_type ρ κ} (h : s.v ≠ 0) (hj : #I ≤ j) : pairing_map s I E j ≠ 0 := by
  obtain ⟨⟨r, i, ω⟩, hu⟩ := existence_of_approximate_point_with_bound (E := E) h hj
  exact Function.ne_iff.2 ⟨encode_triple s I E j r i ω, (entropy_determinant_bounds.single_term_evaluation r i ω).symm ▸ hu⟩

omit [Fintype ρ] [Fintype κ] in
theorem implies_nonzero_height_pairing_valuation_bounds_2 [DecidableEq ρ] [Nonempty ρ] {s : zeta_function_structure Nat_index_type ρ κ} {Q : path_x Nat_index_type → Prop} (hs : s.is_basis_x Q) :
    s.v ≠ 0 := fun h => by
  obtain ⟨r⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 r
  simpa [h] using hi r

theorem height_pairing_invariant_under_embedding {s : zeta_function_structure Nat_index_type ρ κ} {σ : zeta_function_structure Nat_index_type ρ' κ'} {f : ρ → ρ'} {g : κ → κ'} (hf : Function.Injective f)
    (hg : Function.Injective g) (boolean_component_weight : ∀ r i, σ.v (f r) (g i) = s.v r i)
    (h0 : ∀ r i, σ.v r i ≠ 0 → r ∈ Set.range f ∧ i ∈ Set.range g) (hx : ∀ i, σ.x (g i) = s.x i)
    (hβ : ∀ i, σ.β (g i) = s.β i) (hs : s.v ≠ 0) (hj : #I ≤ j) : local_height_pairing φ σ I j = local_height_pairing φ s I j := by
  rw [local_height_pairing, local_height_pairing, ← scheme_evaluation_at_base_point, ← scheme_evaluation_at_base_point]
  refine (embedding_data_embedding_scheme_construction.val_eq_under_partial_embedding (N := scheme_auxiliary_construction σ I E j) (N' := scheme_auxiliary_construction s I E j) φ _ (fun u => (f u.1, g u.2.1, u.2.2))
    ?_ (fun u => congrArg Int.cast (boolean_component_weight _ _)) ?_ (existence_of_approximate_point_with_bound hs hj) ?_).symm
  · rintro ⟨r, i, ω⟩ hu
    by_contra kernel_nonzero
    obtain ⟨⟨r, rfl⟩, i, rfl⟩ := h0 r i (Int.cast_ne_zero.1 kernel_nonzero)
    exact hu ⟨(r, i, ω), rfl⟩
  · rintro ⟨r, i, ω⟩ ⟨r', i', ω'⟩ ((_ | _) | a) <;> simp [scheme_auxiliary_construction, encode_triple, hf.eq_iff, hg.eq_iff, hx]
  · rintro ⟨r, i, ω⟩
    simp [scheme_auxiliary_construction, encode_triple, beta_minus_scaled_x_function, hx, hβ]

def fin_curry_equiv (s : zeta_function_structure Nat_index_type ρ κ) (s' : zeta_function_structure Nat_index_type ρ' κ') (v : Matrix ρ κ ℤ) (v' : Matrix ρ' κ' ℤ) :
    zeta_function_structure Nat_index_type (ρ ⊕ ρ') (κ ⊕ κ') :=
  ⟨Matrix.fromBlocks v 0 0 v', (s.eval_finset_sum_valuation_height_bounds_5 s').x, (s.eval_finset_sum_valuation_height_bounds_5 s').β⟩

theorem height_pairing_invariant_under_block_combine {s : zeta_function_structure Nat_index_type ρ κ} (s' : zeta_function_structure Nat_index_type ρ' κ') (hs : s.v ≠ 0) (hj : #I ≤ j) :
    local_height_pairing φ (fin_curry_equiv s s' s.v 0) I j = local_height_pairing φ s I j := by
  refine height_pairing_invariant_under_embedding φ Sum.inl_injective Sum.inl_injective (fun _ _ => rfl) ?_ (fun _ => rfl) (fun _ => rfl) hs hj
  rintro (r | r) (i | i) <;> simp [fin_curry_equiv]

theorem phi_of_eq_phi_of_s_prime (s : zeta_function_structure Nat_index_type ρ κ) {s' : zeta_function_structure Nat_index_type ρ' κ'} (hs : s'.v ≠ 0) (hj : #I ≤ j) :
    local_height_pairing φ (fin_curry_equiv s s' 0 s'.v) I j = local_height_pairing φ s' I j := by
  refine height_pairing_invariant_under_embedding φ Sum.inr_injective Sum.inr_injective (fun _ _ => rfl) ?_ (fun _ => rfl) (fun _ => rfl) hs hj
  rintro (r | r) (i | i) <;> simp [fin_curry_equiv]

private theorem additivity_over (s : zeta_function_structure Nat_index_type ρ κ) (s' : zeta_function_structure Nat_index_type ρ' κ') :
    pairing_map (s.eval_finset_sum_valuation_height_bounds_5 s') I E j = pairing_map (fin_curry_equiv s s' s.v 0) I E j + pairing_map (fin_curry_equiv s s' 0 s'.v) I E j := by
  funext z
  simp only [pairing_map, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => sum_congr rfl fun i _ => sum_congr rfl fun ω _ => ?_
  by_cases h : z = encode_triple (s.eval_finset_sum_valuation_height_bounds_5 s') I E j r i ω
  · rw [ite_eq_left h, ite_eq_left (by exact h), ite_eq_left (by exact h)]
    rcases r with r | r <;> rcases i with i | i <;> simp [fin_curry_equiv, zeta_function_structure.eval_finset_sum_valuation_height_bounds_5, zeta_function_structure.transport_object]
  · rw [ite_eq_right h, ite_eq_right (by exact h), ite_eq_right (by exact h), add_zero]

omit [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] in
theorem nonzero_when_either_nonzero {s : zeta_function_structure Nat_index_type ρ κ} {s' : zeta_function_structure Nat_index_type ρ' κ'} (h : s.v ≠ 0 ∨ s'.v ≠ 0) : (s.eval_finset_sum_valuation_height_bounds_5 s').v ≠ 0 := fun h0 => by
  have h1 := Matrix.fromBlocks_inj.1 (h0.trans Matrix.fromBlocks_zero.symm)
  exact h.elim (· h1.1) (· h1.2.2.2)

theorem exp_height_subadditivity {s : zeta_function_structure Nat_index_type ρ κ} {s' : zeta_function_structure Nat_index_type ρ' κ'} (hs : s.v ≠ 0) (hs' : s'.v ≠ 0) (hj : #I ≤ j)
    (hG : 0 < φ.G) : Real.exp (local_height_pairing φ (s.eval_finset_sum_valuation_height_bounds_5 s') I j / φ.G) ≤
      Real.exp (local_height_pairing φ s I j / φ.G) + Real.exp (local_height_pairing φ s' I j / φ.G) := by
  classical
  set T : Bool → _ := fun b => if b then pairing_map (fin_curry_equiv s s' s.v 0) I E j else pairing_map (fin_curry_equiv s s' 0 s'.v) I E j
  have hT : ∑ b, T b = pairing_map (s.eval_finset_sum_valuation_height_bounds_5 s') I E j := by simp [T, additivity_over]
  have h := φ.exp_height_sum_le_sum_exp_height T (beta_minus_scaled_x_function (s.eval_finset_sum_valuation_height_bounds_5 s') I E j) le_rfl hG (hT ▸ constructed_vector_nonzero (nonzero_when_either_nonzero (.inl hs)) hj)
  rw [hT] at h
  refine h.trans ((sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le).trans_eq ?_)
  rw [Fintype.sum_bool, ← height_pairing_invariant_under_block_combine φ s' hs hj, ← phi_of_eq_phi_of_s_prime φ s hs' hj]
  rfl

theorem val_equals_phi_plus_log_card {M : Type} [Fintype M] {S : Finset (bool_or_finset_sum E)} (ho : .inl false ∈ S) (m₀ : M)
    {s : zeta_function_structure Nat_index_type ρ κ} (hs : s.v ≠ 0) (hj : #I ≤ j) :
    (product_lattice ho m₀ (scheme_auxiliary_construction s I E j)).val φ (.inl false) (fun a => beta_minus_scaled_x_function s I E j (.inl false) a.1) =
      local_height_pairing φ s I j + φ.g S * Real.log (Fintype.card M) :=
  (val_product_formula_height_pairing_valuation_bounds_2 φ ho m₀ (existence_of_approximate_point_with_bound hs hj) _).trans (congrArg (· + _) (scheme_evaluation_at_base_point φ s))

theorem phi_of_self_equals_phi_plus_log2 {s : zeta_function_structure Nat_index_type ρ κ} (hs : s.v ≠ 0) (hj : #I ≤ j) :
    local_height_pairing φ (s.eval_finset_sum_valuation_height_bounds_5 s) I j = local_height_pairing φ s I j + φ.g univ * Real.log 2 := by
  have h := val_equals_phi_plus_log_card φ (mem_univ _) false hs hj
  rw [Fintype.card_bool, Nat.cast_ofNat] at h
  rw [← h, local_height_pairing, ← scheme_evaluation_at_base_point]
  refine (embedding_data_embedding_scheme_construction.val_eq_under_partial_embedding (N := scheme_auxiliary_construction (s.eval_finset_sum_valuation_height_bounds_5 s) I E j) (N' := product_lattice (mem_univ _) false (scheme_auxiliary_construction s I E j)) φ _
    (fun u => if u.2 then (.inl u.1.1, .inl u.1.2.1, u.1.2.2) else (.inr u.1.1, .inr u.1.2.1, u.1.2.2))
    ?_ ?_ ?_ ((existence_of_approximate_point_with_bound hs hj).elim fun u hu => ⟨(u, false), hu⟩) ?_).symm
  · rintro ⟨r | r, i | i, ω⟩ hu
    · exact absurd ⟨((r, i, ω), true), rfl⟩ hu
    · exact Int.cast_zero
    · exact Int.cast_zero
    · exact absurd ⟨((r, i, ω), false), rfl⟩ hu
  · rintro ⟨u, _ | _⟩ <;> rfl
  · rintro ⟨⟨r, i, ω⟩, _ | _⟩ ⟨⟨r', i', ω'⟩, _ | _⟩ ((_ | _) | a) <;>
      simp [product_lattice, scheme_auxiliary_construction, encode_triple, zeta_function_structure.eval_finset_sum_valuation_height_bounds_5, zeta_function_structure.transport_object]
  · rintro ⟨u, _ | _⟩ <;> rfl

private def cross_component_indicator : bool_or_finset_sum E → pair_type_definition (ρ ⊕ ρ') (κ ⊕ κ') I j → ℕ
  | .inl false, (.inl (.inr _), _) => 1
  | .inl true, (.inr (.inl _), _) => 1
  | _, _ => 0

theorem phi_leq_phi (s : zeta_function_structure Nat_index_type ρ κ) (u : Matrix ρ κ' ℤ) (s' : zeta_function_structure Nat_index_type ρ' κ') (hs : (s.eval_finset_sum_valuation_height_bounds_5 s').v ≠ 0) (hj : #I ≤ j) :
    local_height_pairing φ (s.eval_finset_sum_valuation_height_bounds_5 s') I j ≤ local_height_pairing φ (s.transport_object u s') I j := by
  refine restriction_preserves_weighted_val φ cross_component_indicator 1 (fun x hx => ?_) (fun x => ?_) (constructed_vector_nonzero hs hj) _
  · obtain ⟨r, i, ω, rfl, boolean_component_weight⟩ := entropy_determinant_bounds.nonzero_single_term_decomposition hx
    rcases r with r | r <;> rcases i with i | i <;>
      simp [Fintype.sum_sum_type, cross_component_indicator, encode_triple, zeta_function_structure.transport_object] at boolean_component_weight ⊢
  by_cases hx : ∃ r i ω, x = encode_triple (s.eval_finset_sum_valuation_height_bounds_5 s') I E j r i ω
  · obtain ⟨r, i, ω, rfl⟩ := hx
    rw [entropy_determinant_bounds.single_term_evaluation, show pairing_map (s.transport_object u s') I E j (encode_triple (s.eval_finset_sum_valuation_height_bounds_5 s') I E j r i ω) = _ from
      entropy_determinant_bounds.single_term_evaluation r i ω]
    rcases r with r | r <;> rcases i with i | i <;>
      simp [Fintype.sum_sum_type, cross_component_indicator, encode_triple, zeta_function_structure.eval_finset_sum_valuation_height_bounds_5, zeta_function_structure.transport_object]
  · have h0 (w : Matrix ρ κ' ℤ) : pairing_map (s.transport_object w s') I E j x = 0 := by_contra fun h =>
      let ⟨r, i, ω, h1, _⟩ := entropy_determinant_bounds.nonzero_single_term_decomposition h
      hx ⟨r, i, ω, h1⟩
    rw [h0 u, ite_self]
    exact h0 0

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.height_pairing_valuation_bounds
