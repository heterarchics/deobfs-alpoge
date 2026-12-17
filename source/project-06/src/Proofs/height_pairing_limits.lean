module

public import Proofs.scheme_evaluation_construction

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.height_pairing_valuation_bounds
open embedding_scheme_construction
variable {ρ κ ρ' κ' : Type} {F : Flat} {I : Finset Nat_index_type} {E : Finset ℝ}

theorem valid_closed_under_join [DecidableEq ρ] [DecidableEq ρ'] {Q : path_x Nat_index_type → Prop} {s : zeta_function_structure Nat_index_type ρ κ} {s' : zeta_function_structure Nat_index_type ρ' κ'}
    (hs : s.is_basis_x Q) (hs' : s'.is_basis_x Q) : (s.eval_finset_sum_valuation_height_bounds_5 s').is_basis_x Q := by
  refine ⟨Sum.rec hs.1 hs'.1, Sum.rec (fun r => ?_) fun r => ?_⟩
  · obtain ⟨i, hi⟩ := hs.2 r
    exact ⟨.inl i, by rintro (r' | r') <;> simp [zeta_function_structure.eval_finset_sum_valuation_height_bounds_5, zeta_function_structure.transport_object, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 r
    exact ⟨.inr i, by rintro (r' | r') <;> simp [zeta_function_structure.eval_finset_sum_valuation_height_bounds_5, zeta_function_structure.transport_object, hi]⟩

theorem energy_components_positive [DecidableEq ρ] [Nonempty ρ] {s : zeta_function_structure Nat_index_type ρ κ} (hs : s.is_basis_x (modular_action_structure I E)) : ∀ e ∈ E, 0 < e :=
  let ⟨i, _⟩ := hs.2 (Classical.arbitrary ρ)
  (hs.1 i).2.2.1

theorem tendsto_second_component_zero : Tendsto (fun p : ℕ × ℕ => eval_option_pl_u p.2) seq_elem (𝓝 0) := by
  have h1 : Tendsto eval_option_pl_u atTop (𝓝 0) := Real.sqrt_zero ▸
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))).sqrt
  exact h1.comp (tendsto_atTop.2 fun j => (eventually_positive_second_component j).mono fun _ h => h.2)

theorem filter_first_component_tendsto_atTop : Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ)) seq_elem atTop :=
  tendsto_atTop.2 fun a => eventually_curry_iff.2
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop a).mono fun _ h => .of_forall fun _ => h)

theorem limit_inequality_with_error_bound {f g : ℕ × ℕ → ℝ} {a b : ℝ} (hf : Tendsto f ultrafilter_on_pairs (𝓝 a)) (hg : Tendsto g ultrafilter_on_pairs (𝓝 b))
    (K K' : ℝ) (h : ∀ᶠ p in seq_elem, f p ≤ g p + K * eval_option_pl_u p.2 + K' / p.1) : a ≤ b := by
  have hU : (ultrafilter_on_pairs : Filter (ℕ × ℕ)) ≤ seq_elem := Ultrafilter.of_le _
  have h1 := (hg.add ((tendsto_second_component_zero.mono_left hU).const_mul K)).add
    ((tendsto_const_nhds (x := K')).div_atTop (filter_first_component_tendsto_atTop.mono_left hU))
  rw [mul_zero, add_zero, add_zero] at h1
  exact le_of_tendsto_of_tendsto hf h1 (h.filter_mono hU)

theorem limit_equality_eventually_eq {f g : ℕ × ℕ → ℝ} {a b : ℝ} (hf : Tendsto f ultrafilter_on_pairs (𝓝 a)) (hg : Tendsto g ultrafilter_on_pairs (𝓝 b))
    (h : ∀ᶠ p in seq_elem, f p = g p) : a = b :=
  tendsto_nhds_unique_of_eventuallyEq hf hg (h.filter_mono (Ultrafilter.of_le _))

variable (Φ : approximation_data_indexed_norm_entropy_fiber F I E)

theorem g_univ_equals_G {p : ℕ × ℕ} (hp : 0 < p.1) : (Φ.Φ p).g univ = (Φ.Φ p).G := by
  have : Nonempty (univ : Finset (bool_or_finset_sum E)) := ⟨⟨.inl false, mem_univ _⟩⟩
  rw [Φ.E_g_eq_algebraMap, Φ.G_expand_sum p hp, F.f_g_eq, schmidt_bound_equals_mean_width_of_range, schmidt_bound_equals_mean_width_of_range]
  congr 1
  exact Set.ext fun _ => ⟨fun ⟨v, h⟩ => ⟨v, h⟩, fun ⟨v, h⟩ => ⟨⟨v, mem_univ v⟩, h⟩⟩

theorem G_bounded_by_first_plus_error (hE : ∀ e ∈ E, 0 < e) :
    ∃ K : ℝ, ∀ p : ℕ × ℕ, 0 < p.1 → p.1 ≤ (Φ.Φ p).G ∧ (Φ.Φ p).G ≤ p.1 + K * eval_option_pl_u p.2 :=
  (flat_approx_bound hE).imp fun _ h p hp => Φ.G_expand_sum p hp ▸ h p.2 p.1 p.1.cast_nonneg

theorem g_on_edge_set_bounded (hE : ∀ e ∈ E, 0 < e) : ∃ K : ℝ, ∀ p : ℕ × ℕ, (Φ.Φ p).g (lift_to_extended_index E) ≤ K * eval_option_pl_u p.2 := by
  obtain ⟨n, e, he⟩ := sorted_enumeration_exists hE
  have : Nonempty (lift_to_extended_index E) := ⟨⟨_, false_in_complement_finset⟩⟩
  exact ⟨e (Fin.last n), fun p =>
    ((Φ.E_g_eq_algebraMap p _).trans (F.f_g_eq _)).trans_le (sup_upper_bound hE p.2 (he.nonneg_s _) he.sorted_enumeration_le_last)⟩

private theorem exp_inequality_upper_bound {G L K b t c : ℝ} (hL : 0 < L) (hG : L ≤ G) (hK : K ≤ L) (hb : 1 ≤ b) (ht : |t| ≤ K) :
    Real.exp ((t / b + L * (Real.log b + c)) / G) ≤ Real.exp (L * c / G) * (b + t / G + K ^ 2 / (G * L)) := by
  have h_min_spec : 0 < G := hL.trans_le hG
  have corollary_Q : 0 < b := one_pos.trans_le hb
  have hx : |t / b / G| ≤ 1 := by
    rw [abs_div, abs_div, abs_of_pos corollary_Q, abs_of_pos h_min_spec, div_le_one h_min_spec]
    exact (div_le_self (abs_nonneg t) hb).trans (ht.trans (hK.trans hG))
  have h1 : Real.exp (L * Real.log b / G) ≤ b := by
    refine (Real.exp_le_exp.2 ?_).trans_eq (Real.exp_log corollary_Q)
    rw [div_le_iff₀' h_min_spec]
    exact mul_le_mul_of_nonneg_right hG (Real.log_nonneg hb)
  have h2 : b * (t / b / G) ^ 2 ≤ K ^ 2 / (G * L) := by
    have height_of_pair_u_one : t ^ 2 ≤ K ^ 2 := sq_abs t ▸ pow_le_pow_left₀ (abs_nonneg t) ht 2
    calc b * (t / b / G) ^ 2 = t ^ 2 / (G * (b * G)) := by field_simp
      _ ≤ K ^ 2 / (G * L) := by
        gcongr
        exact hG.trans (le_mul_of_one_le_left h_min_spec.le hb)
  have h3 : b * Real.exp (t / b / G) ≤ b + t / G + K ^ 2 / (G * L) := by
    have h4 := mul_le_mul_of_nonneg_left (le_of_abs_le (Real.abs_exp_sub_one_sub_id_le hx)) corollary_Q.le
    have h5 : b * (t / b / G) = t / G := by field_simp
    linarith
  calc Real.exp ((t / b + L * (Real.log b + c)) / G)
      = Real.exp (L * c / G) * (Real.exp (L * Real.log b / G) * Real.exp (t / b / G)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans h3) (Real.exp_pos _).le

theorem combined_exp_inequality {G L K b b' t t' c a : ℝ} (hL : 0 < L) (hG : L ≤ G) (hK : K ≤ L) (hb : 1 ≤ b) (hb' : 1 ≤ b')
    (ht : |t| ≤ K) (ht' : |t'| ≤ K) (h : Real.exp (a / G) ≤ Real.exp ((t / b + L * (Real.log b + c)) / G) +
      Real.exp ((t' / b' + L * (Real.log b' + c)) / G)) :
    (b + b') * (a - L * (Real.log (b + b') + c)) ≤
      t + t' + (b + b') * Real.log (b + b') * (G - L) + 2 * K ^ 2 / L := by
  have h_min_spec : 0 < G := hL.trans_le hG
  have hB : 0 < b + b' := by linarith
  have h1 := h.trans (add_le_add (exp_inequality_upper_bound hL hG hK hb ht) (exp_inequality_upper_bound hL hG hK hb' ht'))
  have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a / G - L * c / G - Real.log (b + b'))) hB.le
  rw [Real.exp_sub, Real.exp_sub, Real.exp_log hB, mul_div_cancel₀ _ hB.ne'] at h2
  rw [← mul_add, ← div_le_iff₀' (Real.exp_pos _)] at h1
  have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) h_min_spec.le
  have e1 : G * ((b + b') * (a / G - L * c / G - Real.log (b + b') + 1)) =
      (b + b') * (a - L * c - G * Real.log (b + b') + G) := by field_simp
  have e2 : G * (b + t / G + K ^ 2 / (G * L) + (b' + t' / G + K ^ 2 / (G * L))) =
      (b + b') * G + t + t' + 2 * K ^ 2 / L := by field_simp; ring
  linarith

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.height_pairing_valuation_bounds
