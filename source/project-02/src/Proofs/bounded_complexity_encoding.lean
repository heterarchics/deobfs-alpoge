import Proofs.primcodable_interleave_encoding
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding
namespace bounded_complexity_encoding
open MvPolynomial V.extended_scheme_height_properties computable_polynomial_axioms_and_schanuel Encodable

theorem bounded_complexity_transcendence_main_implications.mono {V : Type} {b b' : ℕ} {R : (V → ℂ) → Prop} (h : bounded_complexity_transcendence_main_implications b R) (hb : b ≤ b') : bounded_complexity_transcendence_main_implications b' R :=
  let ⟨E, v, hE, hR⟩ := h; ⟨E, v, hE.trans hb, hR⟩

def bounded_entropy_condition (integral_span_base_change : ℕ → ℕ) : Prop := ∀ (β : Type) [Primcodable β] (l : List β) (b : ℕ), l.length ≤ b →
  (∀ a ∈ l, encode a ≤ b) → encode l ≤ integral_span_base_change b

theorem trivial_list_bounded_complexity (V : Type) (p : Prop) :
    bounded_complexity_transcendence_main_implications (encode ([[(false, [])]] : List signed_nat_list)) fun _ : V → ℂ => p := by
  by_cases hp : p
  · exact ⟨[], fun _ => none, by simp, fun y => ⟨fun _ => ⟨fun _ => 0, by simp⟩, fun _ => hp⟩⟩
  · refine ⟨[[(false, [])]], fun _ => none, le_rfl, fun y => ⟨fun h => absurd h hp, fun ⟨z, hz⟩ => ?_⟩⟩
    have := hz _ List.mem_cons_self
    simp [signed_nat_list.val] at this

theorem negation_bounded_complexity {N : List signed_nat_list → List signed_nat_list} (hN : ∀ E x, ¬satisfiable_by_interleave E x ↔ satisfiable_by_interleave (N E) x) {diophantine_bounded_span : ℕ → ℕ}
    (g_le_n : ∀ a b, encode a ≤ b → encode (N a) ≤ diophantine_bounded_span b) (V : Type) (R : (V → ℂ) → Prop) (b : ℕ)
    (h : bounded_complexity_transcendence_main_implications b R) : bounded_complexity_transcendence_main_implications (diophantine_bounded_span b) fun y => ¬R y := by
  obtain ⟨E, v, hE, hR⟩ := h
  exact ⟨N E, v, g_le_n E b hE, fun y => (not_congr (hR y)).trans (hN E _)⟩

theorem universal_quantifier_bounded_complexity {A : List (List signed_nat_list) → List signed_nat_list} (hA : ∀ L x, list_of_lists_satisfies L x ↔ satisfiable_by_interleave (A L) x) {transfer_structure_congruence : ℕ → ℕ}
    (h_ga_le_as : ∀ a b, encode a ≤ b → encode (A a) ≤ transfer_structure_congruence b) {integral_span_base_change : ℕ → ℕ} (has_deriv_g : bounded_entropy_condition integral_span_base_change)
    (V J : Type) [Finite J] (R : J → (V → ℂ) → Prop) (b : ℕ) (left_kernel_of_one_minus_eps : Nat.card J ≤ b) (h : ∀ j, bounded_complexity_transcendence_main_implications b (R j)) :
    bounded_complexity_transcendence_main_implications (transfer_structure_congruence (integral_span_base_change b)) fun y => ∀ j, R j y := by
  classical
  choose E v hE hR using h
  let e : J ≃ Fin (Nat.card J) := Finite.equivFin J
  obtain ⟨L, hL⟩ : ∃ L, L = List.ofFn fun k : Fin (Nat.card J) => E (e.symm k) := ⟨_, rfl⟩
  let v' : ℕ → Option V := fun m =>
    if h : m.unpair.1 < Nat.card J then v (e.symm ⟨_, h⟩) m.unpair.2 else none
  refine ⟨A L, v', h_ga_le_as L _ (has_deriv_g _ L b (by simpa [hL] using left_kernel_of_one_minus_eps) fun a ha => ?_), fun y => ?_⟩
  · rw [hL] at ha
    obtain ⟨k, rfl⟩ := List.mem_ofFn.1 ha
    exact hE _
  · have key : ∀ k (hk : k < Nat.card J),
        (satisfiable_by_interleave (L.getD k []) fun i => (v' (Nat.pair k i)).elim 0 y) ↔ R (e.symm ⟨k, hk⟩) y := by
      intro k hk
      rw [hL, list_of_fn_getD_eq_apply _ _ hk, hR]
      have : (fun i => (v' (Nat.pair k i)).elim 0 y) = fun i => (v (e.symm ⟨k, hk⟩) i).elim 0 y :=
        funext fun i => by simp [v', hk]
      rw [this]
    rw [← hA]
    unfold list_of_lists_satisfies
    have hlen : L.length = Nat.card J := by rw [hL, List.length_ofFn]
    simp only [hlen, List.mem_range]
    constructor
    · exact fun hy k hk => (key k hk).2 (hy _)
    · intro hy j
      have := (key (e j) (e j).2).1 (hy _ (e j).2)
      simpa using this

theorem polynomial_zero_set_bounded_complexity (T : hypotheses) {integral_span_base_change : ℕ → ℕ} (has_deriv_g : bounded_entropy_condition integral_span_base_change) {Z : signed_nat_list → List signed_nat_list}
    (morphism_evaluation_at_points : ∀ c x, aeval x (signed_nat_list.val (X : ℕ → MvPolynomial ℕ ℤ) c) = 0 ↔ satisfiable_by_interleave (Z c) x) {gl_int : ℕ → ℕ}
    (h_gl_int_membership : ∀ a b, encode a ≤ b → encode (Z a) ≤ gl_int b) (V : Type) (p : MvPolynomial V ℤ) (b : ℕ)
    (hp : mv_poly_size p ≤ b) : bounded_complexity_transcendence_main_implications (gl_int (integral_span_base_change (b + (integral_span_base_change (b * b + b) + 2) ^ 2))) fun y => aeval y p = 0 := by
  classical
  have l_ne_one : mv_poly_coeff_sum_nat_abs_bounded_complexity_encoding p ≤ b := by unfold mv_poly_size at hp; unfold mv_poly_coeff_sum_nat_abs_bounded_complexity_encoding; omega
  have total_coeff_degree : p.totalDegree ≤ b := by unfold mv_poly_size at hp; omega
  let g : Fin p.vars.card → V := fun k => (p.vars.equivFin.symm k).1
  have gi : Function.Injective g := fun k k' h => p.vars.equivFin.symm.injective (Subtype.ext h)
  obtain ⟨q, hq⟩ := exists_rename_eq_of_vars_subset_range p g gi
    (fun a ha => ⟨p.vars.equivFin ⟨a, ha⟩, by simp [g]⟩)
  let φ : V → ℕ := fun a => if h : a ∈ p.vars then (p.vars.equivFin ⟨a, h⟩ : ℕ) else 0
  have hφg : φ ∘ g = Fin.val := funext fun k => by simp [φ, g]
  have hf : rename Fin.val q = rename φ p := by
    calc rename Fin.val q = rename (φ ∘ g) q := by rw [hφg]
      _ = rename φ (rename g q) := (rename_rename g φ q).symm
      _ = rename φ p := by rw [hq]
  obtain ⟨r, hr, hlen, h_nat_degree_bound_3⟩ := (T.code [] []).2.2.2.2.2.2 (rename Fin.val q)
  let v : ℕ → Option V := fun k => if h : k < p.vars.card then some (g ⟨k, h⟩) else none
  refine ⟨Z r, v, h_gl_int_membership r _ ?_, fun y => ?_⟩
  · have hn : p.vars.card ≤ b * b :=
      (mv_poly_vars_card_le_coeff_sum_times_degree p).trans (Nat.mul_le_mul l_ne_one total_coeff_degree)
    have hfd : (rename Fin.val q).totalDegree ≤ b := by rw [hf]; exact (totalDegree_rename_le _ _).trans total_coeff_degree
    have lead_neq_r : r.length ≤ b := by
      rw [hlen]
      have := mv_poly_rename_coeff_sum_le φ p
      rw [← hf] at this
      exact this.trans l_ne_one
    refine has_deriv_g _ r _ (by omega) fun m hm => ?_
    have hd := h_nat_degree_bound_3 m hm
    have hml : m.2.length ≤ b := by
      have := le_totalDegree hd
      rw [show ((m.2 : Multiset ℕ).toFinsupp.sum fun _ e => e) = (m.2 : Multiset ℕ).toFinsupp.sum fun _ => id
        from rfl, Multiset.toFinsupp_sum_eq, Multiset.coe_card] at this
      omega
    have hmi : ∀ i ∈ m.2, encode i ≤ b * b + b := by
      intro i hi
      rw [encode_nat]
      have frame_derivative_formula : i ∈ (rename Fin.val q).vars :=
        (mem_vars_iff_mem_support i).2 ⟨_, hd, by simpa [Multiset.toFinsupp_support] using hi⟩
      rw [hf] at frame_derivative_formula
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (vars_rename φ p frame_derivative_formula)
      have : φ a < p.vars.card := by simp only [φ, ha, dite_true]; exact Fin.isLt _
      omega
    have h2 := has_deriv_g ℕ m.2 (b * b + b) (by nlinarith) hmi
    have h3 := encode_pair_bound_bounded_complexity_encoding m.1 m.2
    have h4 := encode_bool_bound m.1
    have h5 : (encode m.1 + encode m.2 + 1) ^ 2 ≤ (integral_span_base_change (b * b + b) + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have e : encode m = encode (m.1, m.2) := rfl
    omega
  · rw [← morphism_evaluation_at_points r]
    change aeval y p = 0 ↔ aeval (fun i => (v i).elim 0 y) (signed_nat_list.val X r) = 0
    have hy : aeval y p = aeval (y ∘ g) q := by rw [← aeval_rename, hq]
    rw [hr, aeval_rename, hy]
    have : (fun i => (v i).elim 0 y) ∘ Fin.val = y ∘ g := funext fun k => by simp [v, k.2]
    rw [this]

theorem pair_encoding_bound {integral_span_base_change : ℕ → ℕ} (has_deriv_g : bounded_entropy_condition integral_span_base_change) (E : List signed_nat_list) (s : List (Option (Bool × ℕ))) (b : ℕ)
    (hE : encode E ≤ b) (hs : s.length ≤ b) (ht : ∀ q ∈ s, ∀ t ∈ q, t.2 ≤ b) :
    encode ((E, s) : interleave_code_type) ≤ (b + integral_span_base_change ((b + 2) ^ 2 + 1) + 1) ^ 2 := by
  have h1 := has_deriv_g _ s ((b + 2) ^ 2 + 1) (by nlinarith) fun q hq => encode_option_bool_nat_bound q b (ht q hq)
  exact (encode_pair_bound_bounded_complexity_encoding E s).trans (Nat.pow_le_pow_left (by omega) 2)

theorem sum_type_bounded_complexity (S : encoding_axioms) {U : interleave_code_type → List signed_nat_list} (hU : ∀ a x, interleave_satisfaction a x ↔ satisfiable_by_interleave (U a) x) {g_subgroup_of_units : ℕ → ℕ}
    (hGU : ∀ a b, encode a ≤ b → encode (U a) ≤ g_subgroup_of_units b) {integral_span_base_change : ℕ → ℕ} (has_deriv_g : bounded_entropy_condition integral_span_base_change)
    (V W : Type) (R : (V ⊕ W → ℂ) → Prop) (b : ℕ) (h : bounded_complexity_transcendence_main_implications b R) :
    bounded_complexity_transcendence_main_implications (g_subgroup_of_units ((b + integral_span_base_change ((b + 2) ^ 2 + 1) + 1) ^ 2)) fun y => ∃ a, R (Sum.elim y a) := by
  classical
  obtain ⟨E, v, hE, hR⟩ := h
  let kf : Option (V ⊕ W) → ℕ := fun o => if h : ∃ i, v i = o then Nat.find h else 0
  have monotone_cyclotomic_field_height_bounds : ∀ i, kf (v i) ≤ i := fun i => by
    have h : ∃ j, v j = v i := ⟨i, rfl⟩
    simp only [kf, h, dite_true]; exact Nat.find_min' _ rfl
  have h_v_kf_id : ∀ i, v (kf (v i)) = v i := fun i => by
    have h : ∃ j, v j = v i := ⟨i, rfl⟩
    simp only [kf, h, dite_true]; exact Nat.find_spec h
  let sf : ℕ → Option (Bool × ℕ) := fun i => match v i with
    | some (Sum.inl _) => some (false, i)
    | some (Sum.inr _) => some (true, kf (v i))
    | none => none
  obtain ⟨s, hs⟩ : ∃ s, s = List.ofFn fun i : Fin (encode E) => sf i := ⟨_, rfl⟩
  let v' : ℕ → Option V := fun i => match v i with
    | some (Sum.inl a) => some a
    | _ => none
  refine ⟨U (E, s), v', hGU _ _ (pair_encoding_bound has_deriv_g E s b hE (by rw [hs, List.length_ofFn]; exact hE) ?_), fun y => ?_⟩
  · intro q hq t ht
    rw [hs] at hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hq
    have hi : (i : ℕ) < b := lt_of_lt_of_le i.2 hE
    simp only [sf] at ht
    split at ht
    · simp at ht; rw [← ht]; exact hi.le
    · simp at ht; rw [← ht]; exact (monotone_cyclotomic_field_height_bounds i).trans hi.le
    · simp at ht
  ·
    have pt : ∀ (z : ℕ → ℂ) (a : W → ℂ), (∀ i w, v i = some (Sum.inr w) → z (kf (v i)) = a w) →
        ∀ i < encode E, interleave_value_select s (fun i => (v' i).elim 0 y) z i = (v i).elim 0 (Sum.elim y a) := by
      intro z a hza i hi
      have hsi : s.getD i none = sf i := by rw [hs, list_of_fn_getD_eq_apply _ _ hi]
      unfold interleave_value_select
      rw [hsi]
      rcases tendsto_v : v i with _ | a' | w
      · simp [sf, tendsto_v]
      · simp [sf, v', tendsto_v]
      · simp only [sf, tendsto_v, Option.elim, Bool.cond_true, Sum.elim_inr]
        rw [← tendsto_v]
        exact hza i w tendsto_v
    rw [← hU]
    unfold interleave_satisfaction
    simp only [hR]
    constructor
    · rintro ⟨a, ha⟩
      let z : ℕ → ℂ := fun k => match v k with
        | some (Sum.inr w) => a w
        | _ => 0
      refine ⟨z, (iff_le_lipschitz_evaluation_approximation_bounds S (pt z a fun i w hw => ?_)).2 ha⟩
      have hk := h_v_kf_id i
      rw [hw] at hk
      simp only [z, hw, hk]
    · rintro ⟨z, hz⟩
      exact ⟨fun w => z (kf (some (Sum.inr w))), (iff_le_lipschitz_evaluation_approximation_bounds S (pt z _ fun i w hw => by rw [hw])).1 hz⟩

theorem reindex_bounded_complexity (S : encoding_axioms) {U : interleave_code_type → List signed_nat_list} (hU : ∀ a x, interleave_satisfaction a x ↔ satisfiable_by_interleave (U a) x) {g_subgroup_of_units : ℕ → ℕ}
    (hGU : ∀ a b, encode a ≤ b → encode (U a) ≤ g_subgroup_of_units b) {integral_span_base_change : ℕ → ℕ} (has_deriv_g : bounded_entropy_condition integral_span_base_change)
    (V : Type) (R : (V → ℂ) → Prop) (e : V → ℕ) (b : ℕ) (h : bounded_complexity_transcendence_main_implications b R) (he : ∀ v, e v ≤ b) :
    ∃ E : List signed_nat_list, encode E ≤ g_subgroup_of_units ((b + integral_span_base_change ((b + 2) ^ 2 + 1) + 1) ^ 2) ∧
      ∀ x : ℕ → ℂ, R (x ∘ e) ↔ satisfiable_by_interleave E x := by
  obtain ⟨E, v, hE, hR⟩ := h
  obtain ⟨s, hs⟩ : ∃ s, s = List.ofFn fun i : Fin (encode E) => (v i).map fun a => (false, e a) := ⟨_, rfl⟩
  refine ⟨U (E, s), hGU _ _ (pair_encoding_bound has_deriv_g E s b hE (by rw [hs, List.length_ofFn]; exact hE) ?_), fun x => ?_⟩
  · intro q hq t ht
    rw [hs] at hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hq
    obtain ⟨a, -, rfl⟩ := Option.mem_map.1 ht
    exact he a
  · have pt : ∀ z : ℕ → ℂ, ∀ i < encode E, interleave_value_select s x z i = (v i).elim 0 (x ∘ e) := by
      intro z i hi
      unfold interleave_value_select
      rw [hs, list_of_fn_getD_eq_apply _ _ hi]
      cases v i <;> simp
    rw [← hU, hR]
    unfold interleave_satisfaction
    exact ⟨fun h => ⟨fun _ => 0, (iff_le_lipschitz_evaluation_approximation_bounds S (pt _)).2 h⟩, fun ⟨z, hz⟩ => (iff_le_lipschitz_evaluation_approximation_bounds S (pt z)).1 hz⟩

end bounded_complexity_encoding
end bounded_height_framework.algebraic_independence_bounding
