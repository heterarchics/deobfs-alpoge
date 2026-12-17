module

public import Proofs.valuation_product_bounds_2
public import Proofs.embedding_scheme_construction
import Proofs.basis_coordinate_extraction
import Proofs.schwarz_lemma_log_correction

@[expose] public section

open Finset
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.height_pairing_valuation_bounds
open embedding_scheme_construction
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ}
  {I : Finset Nat_index_type} {j : ℕ}
  (φ : height_function_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E))

abbrev local_height_pairing (φ : height_function_structure_indexed_norm_entropy_fiber (bool_or_finset_sum E)) (s : zeta_measure_structure Nat_index_type ρ κ) (I : Finset Nat_index_type) (j : ℕ) : ℝ :=
  φ.sup_valuation_ratio (scaled_indicator s I E j) (beta_minus_scaled_x_function s I E j)

theorem existence_of_approximate_point_with_bound {s : zeta_measure_structure Nat_index_type ρ κ} (h : s.v ≠ 0) (hj : #I ≤ j) :
    ∃ u, (scheme_auxiliary_construction s I E j).c u ≠ 0 := by
  obtain ⟨r, hr⟩ := Function.ne_iff.1 h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hr
  obtain ⟨ω⟩ := evaluation_continuity_factorization.omega_S_nonempty hj
  exact ⟨(r, i, ω), by simpa [scheme_auxiliary_construction] using hi⟩

theorem nonzero_height_pairing_valuation_bounds {s : zeta_measure_structure Nat_index_type ρ κ} (h : s.v ≠ 0) (hj : #I ≤ j) : scaled_indicator s I E j ≠ 0 := by
  obtain ⟨⟨r, i, ω⟩, hu⟩ := existence_of_approximate_point_with_bound (E := E) h hj
  exact Function.ne_iff.2 ⟨_, (entropy_determinant_bounds.coordinate_extraction r i ω).trans_ne hu⟩

omit [Fintype ρ] [Fintype κ] in
theorem implies_nonzero_height_pairing_valuation_bounds_3 [DecidableEq ρ] [Nonempty ρ] {s : zeta_measure_structure Nat_index_type ρ κ} {Q : path_x Nat_index_type → Prop}
    (hs : s.is_basis_x Q) :
    s.v ≠ 0 := fun h0 => by
  obtain ⟨r⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 r
  simpa [h0] using hi r

theorem invariant_under_embedding_height_pairing_valuation_bounds {s : zeta_measure_structure Nat_index_type ρ κ} {σ : zeta_measure_structure Nat_index_type ρ' κ'} {f : ρ → ρ'} {g : κ → κ'}
    (hf : Function.Injective f)
    (hg : Function.Injective g) (boolean_component_weight : ∀ r i, σ.v (f r) (g i) = s.v r i)
    (h0 : ∀ r i, σ.v r i ≠ 0 → r ∈ Set.range f ∧ i ∈ Set.range g) (hx : ∀ i, σ.x (g i) = s.x i)
    (hβ : ∀ i, σ.β (g i) = s.β i) (hs : s.v ≠ 0) (hj : #I ≤ j) :
    local_height_pairing φ σ I j = local_height_pairing φ s I j := by
  simp only [local_height_pairing, ← inl_false_eval_embedding_scheme_construction]
  refine .symm (embedding_data_embedding_scheme_construction.val_equality_via_partial_embedding φ (.inl false)
    (fun u : ρ × κ × evaluation_continuity_factorization I j => (f u.1, g u.2.1, u.2.2)) ?_ ?_ ?_ (existence_of_approximate_point_with_bound hs hj) ?_)
  · rintro ⟨r, i, ω⟩ hu
    by_contra hc
    obtain ⟨⟨r, rfl⟩, ⟨i, rfl⟩⟩ := h0 r i (by simpa [scheme_auxiliary_construction] using hc)
    exact hu ⟨(r, i, ω), rfl⟩
  · rintro ⟨r, i, ω⟩
    simp [scheme_auxiliary_construction, boolean_component_weight]
  · rintro ⟨r, i, ω⟩ ⟨r', i', ω'⟩ ((_ | _) | a) <;>
      simp [scheme_auxiliary_construction, encode_triple, hf.eq_iff, hg.eq_iff, hx]
  · rintro ⟨r, i, ω⟩
    simp [scheme_auxiliary_construction, encode_triple, beta_minus_scaled_x_function, hx, hβ]

def fin_curry_equiv (s : zeta_measure_structure Nat_index_type ρ κ) (s' : zeta_measure_structure Nat_index_type ρ' κ') (v : Matrix ρ κ ℤ) (v' : Matrix ρ' κ' ℤ) :
    zeta_measure_structure Nat_index_type (ρ ⊕ ρ') (κ ⊕ κ') :=
  ⟨Matrix.fromBlocks v 0 0 v', (s.height_sum_le_bounded_arithmetic_instances_3 s').x, (s.height_sum_le_bounded_arithmetic_instances_3 s').β⟩

theorem first_component_invariant {s : zeta_measure_structure Nat_index_type ρ κ} (s' : zeta_measure_structure Nat_index_type ρ' κ') (hs : s.v ≠ 0) (hj : #I ≤ j) :
    local_height_pairing φ (fin_curry_equiv s s' s.v 0) I j = local_height_pairing φ s I j :=
  invariant_under_embedding_height_pairing_valuation_bounds φ Sum.inl_injective Sum.inl_injective
    (fun _ _ => rfl) (by rintro (r | r) (i | i) h <;> simp_all [fin_curry_equiv])
    (fun _ => rfl) (fun _ => rfl) hs hj

theorem second_component_invariant (s : zeta_measure_structure Nat_index_type ρ κ) {s' : zeta_measure_structure Nat_index_type ρ' κ'} (hs : s'.v ≠ 0) (hj : #I ≤ j) :
    local_height_pairing φ (fin_curry_equiv s s' 0 s'.v) I j = local_height_pairing φ s' I j :=
  invariant_under_embedding_height_pairing_valuation_bounds φ Sum.inr_injective Sum.inr_injective
    (fun _ _ => rfl) (by rintro (r | r) (i | i) h <;> simp_all [fin_curry_equiv])
    (fun _ => rfl) (fun _ => rfl) hs hj

private theorem additive_decomposition_height_pairing_valuation_bounds (s : zeta_measure_structure Nat_index_type ρ κ) (s' : zeta_measure_structure Nat_index_type ρ' κ') :
    scaled_indicator (s.height_sum_le_bounded_arithmetic_instances_3 s') I E j = scaled_indicator (fin_curry_equiv s s' s.v 0) I E j + scaled_indicator (fin_curry_equiv s s' 0 s'.v) I E j := by
  funext z
  simp only [scaled_indicator, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => sum_congr rfl fun i _ => sum_congr rfl fun ω _ => ?_
  have hl (v v') :
      encode_triple (fin_curry_equiv s s' v v') I E j r i ω = encode_triple (s.height_sum_le_bounded_arithmetic_instances_3 s') I E j r i ω := rfl
  rw [hl, hl]
  split_ifs <;> rcases r with r | r <;> rcases i with i | i <;> simp [fin_curry_equiv, zeta_measure_structure.height_sum_le_bounded_arithmetic_instances_3, zeta_measure_structure.extract_fin_option]

omit [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] in
theorem join_nonzero {s : zeta_measure_structure Nat_index_type ρ κ} {s' : zeta_measure_structure Nat_index_type ρ' κ'} (h : s.v ≠ 0 ∨ s'.v ≠ 0) :
    (s.height_sum_le_bounded_arithmetic_instances_3 s').v ≠ 0 := by
  change Matrix.fromBlocks s.v 0 0 s'.v ≠ 0
  rw [← Matrix.fromBlocks_zero, Ne, Matrix.fromBlocks_inj]
  exact fun h' => h.elim (· h'.1) (· h'.2.2.2)

theorem exp_subadditivity_join {s : zeta_measure_structure Nat_index_type ρ κ} {s' : zeta_measure_structure Nat_index_type ρ' κ'} (hs : s.v ≠ 0) (hs' : s'.v ≠ 0)
    (hj : #I ≤ j)
    (hG : 0 < φ.G) : Real.exp (local_height_pairing φ (s.height_sum_le_bounded_arithmetic_instances_3 s') I j / φ.G) ≤
      Real.exp (local_height_pairing φ s I j / φ.G) + Real.exp (local_height_pairing φ s' I j / φ.G) := by
  have h := φ.entropy_exp_sum_inequality
    (fun b => bif b then scaled_indicator (fin_curry_equiv s s' s.v 0) I E j else scaled_indicator (fin_curry_equiv s s' 0 s'.v) I E j)
    (beta_minus_scaled_x_function (s.height_sum_le_bounded_arithmetic_instances_3 s') I E j) le_rfl hG
  simp only [Fintype.sum_bool, cond_true, cond_false, ← additive_decomposition_height_pairing_valuation_bounds] at h
  rw [← first_component_invariant φ s' hs hj, ← second_component_invariant φ s hs' hj]
  exact ((h (nonzero_height_pairing_valuation_bounds (join_nonzero (.inl hs)) hj)).trans
    (sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le)).trans_eq (Fintype.sum_bool _)

theorem fiber_count_with_log_card {M : Type} [Fintype M] {S : Finset (bool_or_finset_sum E)} (ho : .inl false ∈ S)
    (m₀ : M)
    {s : zeta_measure_structure Nat_index_type ρ κ} (hs : s.v ≠ 0) (hj : #I ≤ j) :
    (product_lattice ho m₀ (scheme_auxiliary_construction s I E j)).val φ (.inl false)
      (fun a => beta_minus_scaled_x_function s I E j (.inl false) a.1) =
      local_height_pairing φ s I j + φ.g S * Real.log (Fintype.card M) := by
  rw [val_product_formula_height_pairing_valuation_bounds_3 φ ho m₀ (existence_of_approximate_point_with_bound hs hj) (beta_minus_scaled_x_function s I E j (.inl false)), inl_false_eval_embedding_scheme_construction]

theorem selfjoin_adds_log_two {s : zeta_measure_structure Nat_index_type ρ κ} (hs : s.v ≠ 0) (hj : #I ≤ j) :
    local_height_pairing φ (s.height_sum_le_bounded_arithmetic_instances_3 s) I j = local_height_pairing φ s I j + φ.g univ * Real.log 2 := by
  have h := fiber_count_with_log_card φ (S := univ) (mem_univ _) true hs hj
  rw [Fintype.card_bool, Nat.cast_ofNat] at h
  rw [← h, local_height_pairing, ← inl_false_eval_embedding_scheme_construction]
  refine .symm (embedding_data_embedding_scheme_construction.val_equality_via_partial_embedding φ (.inl false)
    (fun p : (ρ × κ × evaluation_continuity_factorization I j) × Bool => bif p.2 then (Sum.inl p.1.1, Sum.inl p.1.2.1, p.1.2.2)
      else (Sum.inr p.1.1, Sum.inr p.1.2.1, p.1.2.2)) ?_ ?_ ?_
    ((existence_of_approximate_point_with_bound hs hj).elim fun u hu => ⟨(u, true), hu⟩) ?_)
  · rintro ⟨r | r, i | i, ω⟩ hu
    on_goal 4 => exact absurd ⟨((r, i, ω), false), rfl⟩ hu
    on_goal 1 => exact absurd ⟨((r, i, ω), true), rfl⟩ hu
    all_goals simp [scheme_auxiliary_construction, zeta_measure_structure.height_sum_le_bounded_arithmetic_instances_3, zeta_measure_structure.extract_fin_option]
  · rintro ⟨⟨r, i, ω⟩, _ | _⟩ <;> rfl
  · rintro ⟨⟨r, i, ω⟩, _ | _⟩ ⟨⟨r', i', ω'⟩, _ | _⟩ ((_ | _) | a) <;>
      simp [scheme_auxiliary_construction, product_lattice, encode_triple, zeta_measure_structure.height_sum_le_bounded_arithmetic_instances_3, zeta_measure_structure.extract_fin_option]
  · rintro ⟨⟨r, i, ω⟩, _ | _⟩ <;> rfl

private def cross_component_indicator : bool_or_finset_sum E → pair_type_definition (ρ ⊕ ρ') (κ ⊕ κ') I j → ℕ
  | .inl false, (.inl (.inr _), _) => 1
  | .inl true, (.inr (.inl _), _) => 1
  | _, _ => 0

theorem join_le_extend (s : zeta_measure_structure Nat_index_type ρ κ) (u : Matrix ρ κ' ℤ) (s' : zeta_measure_structure Nat_index_type ρ' κ')
    (hs : (s.height_sum_le_bounded_arithmetic_instances_3 s').v ≠ 0) (hj : #I ≤ j) :
    local_height_pairing φ (s.height_sum_le_bounded_arithmetic_instances_3 s') I j ≤ local_height_pairing φ (s.extract_fin_option u s') I j := by
  refine phi_monotone_truncation φ cross_component_indicator 1 (fun x hx => ?_) (fun x => ?_) (nonzero_height_pairing_valuation_bounds hs hj) _
  · obtain ⟨r, i, ω, rfl, h⟩ := entropy_determinant_bounds.nonzero_element_is_basis hx
    rcases r with r | r <;> rcases i with i | i <;>
      simp_all [Fintype.sum_sum_type, cross_component_indicator, encode_triple, zeta_measure_structure.extract_fin_option]
  by_cases hx : ∃ r i ω, x = encode_triple (s.height_sum_le_bounded_arithmetic_instances_3 s') I E j r i ω
  · obtain ⟨r, i, ω, rfl⟩ := hx
    rw [entropy_determinant_bounds.coordinate_extraction, show encode_triple (s.height_sum_le_bounded_arithmetic_instances_3 s') I E j r i ω =
      encode_triple (s.extract_fin_option u s') I E j r i ω from rfl, entropy_determinant_bounds.coordinate_extraction]
    rcases r with r | r <;> rcases i with i | i <;>
      simp [Fintype.sum_sum_type, cross_component_indicator, encode_triple, zeta_measure_structure.height_sum_le_bounded_arithmetic_instances_3, zeta_measure_structure.extract_fin_option]
  rw [show scaled_indicator (s.extract_fin_option u s') I E j x = 0 from ?_, show scaled_indicator (s.height_sum_le_bounded_arithmetic_instances_3 s') I E j x = 0 from ?_,
    ite_self]
    <;> by_contra h
    <;> obtain ⟨r, i, ω, e, -⟩ := entropy_determinant_bounds.nonzero_element_is_basis h
    <;> exact hx ⟨r, i, ω, e⟩

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.height_pairing_valuation_bounds
