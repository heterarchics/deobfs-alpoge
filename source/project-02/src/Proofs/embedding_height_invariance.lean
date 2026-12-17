import Proofs.sigma_equivariant_coefficients

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding

open MvPolynomial Module reduced_basis_valuation special_subvariety_dynamical_conjectures scheme_height_bounds sigma_equivariant_coefficients computable_polynomial_axioms_and_schanuel Encodable V.extended_scheme_height_properties
open scoped Classical

namespace embedding_invariance_and_pairing

theorem property_preserved_under_increasing_bound {V : Type} {b b' : ℕ} {R : (V → ℂ) → Prop} (h : bounded_complexity_transcendence_main_implications b R) (le : b ≤ b') : bounded_complexity_transcendence_main_implications b' R :=
  let ⟨E, v, l, h⟩ := h; ⟨E, v, l.trans le, h⟩

theorem conditional_polynomial_degree_bound {V : Type} (q : Prop) (u : V) : mv_poly_size (if q then 0 else X u : MvPolynomial V ℤ) ≤ 2 := by
  split_ifs
  · simp [mv_poly_size]
  · simp [mv_poly_size, support_X]

theorem sup_equals_sup_over_embedding {k I ι : Type} [Zero k] [Finite I] [Finite ι] (g : k → ℝ) (h0 : g 0 = 0) (hg : ∀ c, 0 ≤ g c)
    (a : ι → k) (e : I → ι) (h : ∀ i ∉ Set.range e, a i = 0) : ⨆ i, g (a i) = ⨆ i, g (a (e i)) := by
  refine le_antisymm (Real.iSup_le (fun i => ?_) (Real.iSup_nonneg fun _ => hg _))
    (Real.iSup_le (fun i => le_ciSup (Finite.bddAbove_range fun i => g (a i)) (e i)) (Real.iSup_nonneg fun _ => hg _))
  by_cases hi : i ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hi
    exact le_ciSup (Finite.bddAbove_range fun i => g (a (e i))) i
  · rw [h i hi, h0]
    exact Real.iSup_nonneg fun _ => hg _

theorem valuation_invariant_under_embedding {L Ω I ι : Type} [Field L] [Field Ω] [Algebra L Ω] [Finite I] [Finite ι] (τ : Ω) (a : ι → Ω) (e : I → ι)
    (h : ∀ i ∉ Set.range e, a i = 0) : logarithmic_supremum L τ a = logarithmic_supremum L τ fun i => a (e i) :=
  congrArg step_mean (funext fun b => congrArg Real.log
    (sup_equals_sup_over_embedding (fun c => (b.1 c : ℝ)) (by simp) (fun _ => NNReal.coe_nonneg _) a e h))

theorem norm_invariant_under_reindexing_embedding_invariance_and_pairing (hP : main_approximation_theorem.main_hypotheses_bundle_main_approximation_theorem) {I ι : Type} [Finite I] [Finite ι] (a : ι → dual_algebraic_closure_Q) (e : I → ι)
    (h : ∀ i ∉ Set.range e, a i = 0) {s : I → dual_algebraic_closure_Q} (hs : ∀ i, a (e i) = s i) (h0 : s ≠ 0) : log_height_with_one a = log_height_with_one s := by
  obtain rfl : (fun i => a (e i)) = s := funext hs
  obtain ⟨E, _, _, _, T, hE⟩ := number_field_finite_subset_range hP ι a
  have h1 := ((hP.sum E T ι a hE).1 fun z => h0 (by rw [z]; rfl)).2
  have h2 := ((hP.sum E T I _ fun i => hE (e i)).1 h0).2
  rw [show (fun v : AbsoluteValue dual_algebraic_closure_Q ℝ => Real.log (⨆ i, v (a i))) = fun v => Real.log (⨆ i, v (a (e i))) from
    funext fun v => congrArg Real.log (sup_equals_sup_over_embedding v v.map_zero v.nonneg a e h), h2] at h1
  have hd : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  exact (mul_left_cancel₀ hd.ne' h1).symm

theorem nonzero_preserved_under_embedding {k I : Type} [Zero k] {r : ℕ} (a : ℕ → k) (e : I → Fin r) (h : ∀ i ∉ Set.range e, a i = 0)
    (h0 : ∃ i < r, a i ≠ 0) : (fun i => a (e i)) ≠ 0 := by
  obtain ⟨i, hi, h0⟩ := h0
  intro z
  refine h0 (by_cases (p := ⟨i, hi⟩ ∈ Set.range e) (fun ⟨j, hj⟩ => ?_) (h ⟨i, hi⟩))
  have := congrFun z j
  rwa [hj] at this

variable {I J : Type} {r : ℕ} (equiv_via_e6 : I → Fin r) (h_wronskian_commute : J → Fin r)

def color_count : I ⊕ J → ℕ := Sum.elim (fun i => 2 * equiv_via_e6 i) fun j => 2 * h_wronskian_commute j + 1

theorem pairing_lt_two_r : ∀ v, color_count equiv_via_e6 h_wronskian_commute v < 2 * r
  | .inl i => by have := (equiv_via_e6 i).2; simp only [color_count, Sum.elim_inl]; omega
  | .inr i => by have := (h_wronskian_commute i).2; simp only [color_count, Sum.elim_inr]; omega

theorem pairing_injective (hI : equiv_via_e6.Injective) (left_kernel_of_one_minus_eps : h_wronskian_commute.Injective) : (color_count equiv_via_e6 h_wronskian_commute).Injective := by
  rintro (i | i) (j | j) h <;> simp only [color_count, Sum.elim_inl, Sum.elim_inr] at h
  · rw [hI (Fin.ext (by omega) : equiv_via_e6 i = equiv_via_e6 j)]
  · omega
  · omega
  · rw [left_kernel_of_one_minus_eps (Fin.ext (by omega) : h_wronskian_commute i = h_wronskian_commute j)]

theorem pad_to_width {k : Type} [Zero k] {x : ℕ → k} (h : ∀ u < 2 * r, u ∉ Set.range (color_count equiv_via_e6 h_wronskian_commute) → x u = 0) :
    (∀ i ∉ Set.range equiv_via_e6, x (2 * i) = 0) ∧ ∀ i ∉ Set.range h_wronskian_commute, x (2 * i + 1) = 0 := by
  refine ⟨fun i hi => h _ (by omega) ?_, fun i hi => h _ (by omega) ?_⟩ <;> rintro ⟨j | j, hj⟩ <;>
    simp only [color_count, Sum.elim_inl, Sum.elim_inr] at hj
  · exact hi ⟨j, Fin.ext (by omega)⟩
  · omega
  · omega
  · exact hi ⟨j, Fin.ext (by omega)⟩

theorem sign_to_pair {G : ℕ → ℕ} (hG : computable_complexity_class G) {R : (I ⊕ J → ℂ) → Prop} {c : ℕ} (h : bounded_complexity_transcendence_main_implications c R) : ∃ E : List signed_nat_list,
    encode E ≤ G (G (c + G 2 + (2 * r + 1)) + 2 * r) ∧ ∀ x, Proj E r x ↔ R (x ∘ color_count equiv_via_e6 h_wronskian_commute) ∧
      ∀ u < 2 * r, u ∉ Set.range (color_count equiv_via_e6 h_wronskian_commute) → x u = 0 := by
  let e : I ⊕ J → Fin (2 * r) := fun v => ⟨_, pairing_lt_two_r equiv_via_e6 h_wronskian_commute v⟩
  have h1 := hG.all (Fin (2 * r)) (Option (Fin (2 * r))) (fun o y => o.elim (R (y ∘ e)) fun u =>
    aeval y (if u.1 ∈ Set.range (color_count equiv_via_e6 h_wronskian_commute) then 0 else X u : MvPolynomial _ ℤ) = 0) (c + G 2 + (2 * r + 1))
    (by simp) fun o => by
      cases o with
      | none => exact property_preserved_under_increasing_bound (h.reindex_chain e) (by omega)
      | some u => exact property_preserved_under_increasing_bound (hG.zero _ _ 2 (by convert conditional_polynomial_degree_bound _ u)) (by omega)
  obtain ⟨E, le, hE⟩ := hG.order _ _ Fin.val _ (property_preserved_under_increasing_bound h1 (Nat.le_add_right _ (2 * r))) fun v => by omega
  refine ⟨E, le, fun x => ?_⟩
  have e1 (y : ℕ → ℂ) : (fun i => if i < 2 * r then x i else y i) ∘ (Fin.val : Fin (2 * r) → ℕ) = x ∘ Fin.val :=
    funext fun i => ite_eq_left i.2
  simp only [Proj, ← hE, e1, exists_const, Option.forall, Option.elim]
  refine and_congr Iff.rfl ⟨fun h u hu hr => ?_, fun h u => ?_⟩
  · have := h ⟨u, hu⟩
    rwa [ite_eq_right hr, aeval_X] at this
  · split_ifs with hr
    · exact map_zero _
    · rw [aeval_X]
      exact h u u.2 hr

theorem option_elim_to_sum (I : Type) [Finite I] {r : ℕ} (h : Nat.card I ≤ r) : ∃ e : I → Fin r, e.Injective :=
  ⟨Fin.castLE h ∘ Finite.equivFin I, (Fin.castLE_injective h).comp (Finite.equivFin I).injective⟩

end embedding_invariance_and_pairing

open embedding_invariance_and_pairing in
theorem adelic_height_bound_condition_transcendence_main_implications : main_implication_chain_3_prop := by
  rintro hP ⟨G, identity_germ, hG⟩ - - ⟨W, ⟨B, tower_height_base, power_bound_formula, hB⟩, hW⟩ - hS P _ I J _ _ R m h_infinite_place measurable_wrt_coord ⟨c, matrix_product_identity_implication, hc⟩ tm
  have auxiliary_expr_a23 := admissible_growth.computable_nat_implies tower_height_base
  obtain ⟨r, tr, hr⟩ : ∃ r : P → ℕ, admissible_growth r ∧ ∀ π, r π = Nat.card (I π) + Nat.card (J π) :=
    ⟨_, h_infinite_place.2.add measurable_wrt_coord.2, fun _ => rfl⟩
  replace matrix_product_identity_implication : admissible_growth (α := P) c := matrix_product_identity_implication
  have t2 := (admissible_growth.const 2).mul tr
  refine ⟨fun π => (B (G (G (c π + G 2 + (2 * r π + 1)) + 2 * r π) + r π + (m π + 1)) + 2).factorial,
    ((auxiliary_expr_a23.comp (((identity_germ.comp ((identity_germ.comp ((matrix_product_identity_implication.add (.const _)).add (t2.add (.const 1)))).add t2)).add tr).add
      (tm.add (.const 1)))).add (.const 2)).nat_factorial.nat_coe_real, fun π hb σ s hs t ht' hR => ?_⟩
  obtain ⟨R', d, hR'⟩ := hc π
  have d' : bounded_complexity_transcendence_main_implications (c π) (R π) := by
    rcases isEmpty_or_nonempty (I π) with h | h
    · exact absurd (Subsingleton.elim _ _) hs
    have := d.reindex_chain (Sum.elim Empty.elim id : Empty ⊕ (I π ⊕ J π) → I π ⊕ J π)
    convert this using 2 with y
    exact hR' (⟨⟩, y) _ ⟨trivial, rfl⟩
  obtain ⟨equiv_via_e6, hI⟩ := option_elim_to_sum (I π) (r := r π) (by rw [hr]; omega)
  obtain ⟨h_wronskian_commute, left_kernel_of_one_minus_eps⟩ := option_elim_to_sum (J π) (r := r π) (by rw [hr]; omega)
  obtain ⟨E, le, hE⟩ := sign_to_pair equiv_via_e6 h_wronskian_commute hG d'
  let y : ℕ → dual_algebraic_closure_Q := Function.extend (color_count equiv_via_e6 h_wronskian_commute) (Sum.elim s t) 0
  have parameter_y_at_least_one (v) : y (color_count equiv_via_e6 h_wronskian_commute v) = Sum.elim s t v := (pairing_injective equiv_via_e6 h_wronskian_commute hI left_kernel_of_one_minus_eps).extend_apply _ _ v
  have residual_vector (u) (h : u ∉ Set.range (color_count equiv_via_e6 h_wronskian_commute)) : y u = 0 := Function.extend_apply' _ _ _ h
  obtain ⟨p1, p2⟩ := pad_to_width equiv_via_e6 h_wronskian_commute fun u _ => residual_vector u
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hs
  obtain ⟨j₀, sieve_bound⟩ := Function.ne_iff.1 ht'
  have l1 : y (2 * equiv_via_e6 i₀) ≠ 0 := fun h => hi₀ ((parameter_y_at_least_one (.inl i₀)).symm.trans h)
  have q_times_H1_times_exp_le_H1_pi : y (2 * h_wronskian_commute j₀ + 1) ≠ 0 := fun h => sieve_bound ((parameter_y_at_least_one (.inr j₀)).symm.trans h)
  obtain ⟨n, hn⟩ := hW E (r π) (m π + 1) (fun L τ b x one_point_to_k lx => by
      obtain ⟨hx, variable_radius_two⟩ := (hE x).1 one_point_to_k
      obtain ⟨q_bracket_bound, pm_identity⟩ := pad_to_width equiv_via_e6 h_wronskian_commute variable_radius_two
      rw [valuation_invariant_under_embedding τ _ equiv_via_e6 q_bracket_bound, valuation_invariant_under_embedding τ _ h_wronskian_commute pm_identity]
      refine hb L τ b _ (nonzero_preserved_under_embedding (fun i => x (2 * i)) equiv_via_e6 q_bracket_bound lx.1) _ (nonzero_preserved_under_embedding (fun i => x (2 * i + 1)) h_wronskian_commute pm_identity lx.2) ?_
      convert hx using 1
      funext v
      cases v <;> rfl) (σ ∘ y)
    ((hE _).2 ⟨by rwa [Function.comp_assoc, show y ∘ color_count equiv_via_e6 h_wronskian_commute = _ from funext parameter_y_at_least_one],
      fun u _ h => by rw [Function.comp, residual_vector u h, map_zero]⟩)
    ⟨⟨_, (equiv_via_e6 i₀).2, (map_ne_zero σ).2 l1⟩, _, (h_wronskian_commute j₀).2, (map_ne_zero σ).2 q_times_H1_times_exp_le_H1_pi⟩
  have key := hS σ _ _ _ _ y ⟨⟨_, (equiv_via_e6 i₀).2, l1⟩, _, (h_wronskian_commute j₀).2, q_times_H1_times_exp_le_H1_pi⟩ hn
  rw [norm_invariant_under_reindexing_embedding_invariance_and_pairing hP _ equiv_via_e6 p1 (fun i => parameter_y_at_least_one (.inl i)) hs, norm_invariant_under_reindexing_embedding_invariance_and_pairing hP _ h_wronskian_commute p2 (fun i => parameter_y_at_least_one (.inr i)) ht'] at key
  have h1 := (hP.part.1 _ _ (Sum.elim s t) (fun i : Fin (2 * r π) => y i) fun u => by
    by_cases h : u.1 ∈ Set.range (color_count equiv_via_e6 h_wronskian_commute)
    · obtain ⟨v, frame_derivative_formula⟩ := h
      exact .inr (.inr ⟨v, by rw [← frame_derivative_formula, parameter_y_at_least_one]⟩)
    · exact .inl (residual_vector u h)).2
  refine key.trans (add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right h1 (by positivity))) ?_)
  exact Nat.cast_le.2 (Nat.factorial_le (Nat.add_le_add_right ((hB _).trans (power_bound_formula (by rw [size_nat_eq_self]; omega))) 2))

end bounded_height_framework.algebraic_independence_bounding
