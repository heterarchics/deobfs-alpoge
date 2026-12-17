module

public import Proofs.cone_pairing_decomposition_2

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.cone_pairing_decomposition
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space

section height_data_structure_ultrafilter_limit_independence

variable {ι : Type} {n : ℕ}

def computable_list_tail (A : ι × Fin n → ℝ≥0) (l : ι) (m : ℕ) : ℝ≥0 :=
  ∑ j : Fin n, if m ≤ (j : ℕ) then A (l, j) else 0

theorem tail_sum_additive_cone_pairing_decomposition (A B : ι × Fin n → ℝ≥0) (l : ι) (m : ℕ) :
    computable_list_tail (A + B) l m = computable_list_tail A l m + computable_list_tail B l m := by
  simp only [computable_list_tail, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

theorem le_tail_sum (A : ι × Fin n → ℝ≥0) (l : ι) {m : ℕ} {j : Fin n} (h : m ≤ j) :
    A (l, j) ≤ computable_list_tail A l m := by
  simpa [h, computable_list_tail] using Finset.single_le_sum (f := fun j : Fin n => if m ≤ (j : ℕ) then A (l, j)
    else 0) (fun _ _ => zero_le) (Finset.mem_univ j)

theorem tail_sum_vanishes_beyond_threshold {A : ι × Fin n → ℝ≥0} {l : ι} {m : ℕ}
    (h : ∀ j : Fin n, m ≤ j → A (l, j) = 0) : computable_list_tail A l m = 0 :=
  Finset.sum_eq_zero fun j _ => by split_ifs with hj; exacts [h j hj, rfl]

variable [DecidableEq ι]

theorem tail_sum_of_single (l₀ : ι) (j₀ : Fin n) (t : ℝ≥0) (l : ι) (m : ℕ) :
    computable_list_tail (Pi.single (l₀, j₀) t) l m = if l = l₀ ∧ m ≤ j₀ then t else 0 := by
  rw [computable_list_tail, Finset.sum_eq_single j₀ (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
  by_cases hl : l = l₀ <;> by_cases hm : m ≤ (j₀ : ℕ) <;> simp [Pi.single_apply, hl, hm]

variable [Fintype ι]

private def size (A : ι × Fin n → ℝ≥0) : ℕ := (Finset.univ.filter fun q => A q ≠ 0).card

private theorem split (C : ι × Fin n → ℝ≥0) (q : ι × Fin n) {t : ℝ≥0} (ht : t ≤ C q) :
    C = Pi.single q t + (C - Pi.single q t) ∧ size (C - Pi.single q t) ≤ size C ∧
      (t = C q → C q ≠ 0 → size (C - Pi.single q t) < size C) := by
  have sub : (Finset.univ.filter fun r => (C - Pi.single q t : ι × Fin n → ℝ≥0) r ≠ 0) ⊆
      Finset.univ.filter fun r => C r ≠ 0 := fun r => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact fun h h0 => h (by simp [h0])
  refine ⟨funext fun r => ?_, Finset.card_le_card sub, fun e h0 =>
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset sub).2 ⟨q, by simpa using h0, by simp [e]⟩)⟩
  by_cases hr : r = q
  · subst hr; simp [add_tsub_cancel_of_le ht]
  · simp [Pi.single_apply, hr]

theorem induction_from_tail_bound (i : ℕ) {P : (ι × Fin n → ℝ≥0) → (ι × Fin n → ℝ≥0) → Prop}
    (add : ∀ A B A' B', P A B → P A' B' → P (A + A') (B + B')) (zero : ∀ B, P 0 B)
    (low : ∀ l (j : Fin n) t, (j : ℕ) < i → P (Pi.single (l, j) t) 0)
    (pair : ∀ l (j j' : Fin n) t, (j : ℕ) ≤ j' + i → P (Pi.single (l, j) t) (Pi.single (l, j') t))
    {A B : ι × Fin n → ℝ≥0} (h : ∀ l m, computable_list_tail A l (m + i) ≤ computable_list_tail B l m) : P A B := by
  induction hs : size A + size B using Nat.strong_induction_on generalizing A B with
  | _ s ih =>
  by_cases hA : A = 0
  · exact hA ▸ zero B
  obtain ⟨⟨l, j⟩, hq⟩ : ∃ q, A q ≠ 0 := by by_contra! c; exact hA (funext c)
  obtain ⟨k, hk, top⟩ := Finset.exists_max_image (Finset.univ.filter fun k : Fin n => A (l, k) ≠ 0)
    (fun k => (k : ℕ)) ⟨j, by simpa using hq⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk top
  have top' : ∀ k' : Fin n, (k : ℕ) < k' → A (l, k') = 0 := fun k' hk' => by_contra fun c => by
    have := top k' c; omega
  rcases lt_or_ge (k : ℕ) i with hki | hki
  · obtain ⟨e, -, lt⟩ := split A (l, k) le_rfl
    have key := add _ _ _ _ (low l k (A (l, k)) hki) (ih _ (hs ▸ Nat.add_lt_add_right (lt rfl hk) _)
      (B := B) (fun l' m => le_add_self.trans ((tail_sum_additive_cone_pairing_decomposition _ _ _ _).symm.trans_le (e ▸ h l' m))) rfl)
    rwa [← e, zero_add] at key
  obtain ⟨k', hk', hB⟩ : ∃ k' : Fin n, (k : ℕ) - i ≤ k' ∧ B (l, k') ≠ 0 := by
    by_contra! c
    have := (le_tail_sum A l (le_refl (k : ℕ))).trans (Nat.sub_add_cancel hki ▸ h l ((k : ℕ) - i))
    exact hk (le_antisymm (tail_sum_vanishes_beyond_threshold (fun j hj => c j hj) ▸ this) zero_le)
  obtain ⟨eA, sc_from_ack_two, h_split_3⟩ := split A (l, k) (min_le_left (A (l, k)) (B (l, k')))
  obtain ⟨eB, filter_bilinear_form_step, h_42⟩ := split B (l, k') (min_le_right (A (l, k)) (B (l, k')))
  set t := min (A (l, k)) (B (l, k'))
  have key := add _ _ _ _ (pair l k k' t (by omega)) (ih _ ?_ (A := A - Pi.single (l, k) t)
    (B := B - Pi.single (l, k') t) (fun l' m => ?_) rfl)
  · rwa [← eA, ← eB] at key
  · rcases min_choice (A (l, k)) (B (l, k')) with e | e
    · exact hs ▸ Nat.add_lt_add_of_lt_of_le (h_split_3 e hk) filter_bilinear_form_step
    · exact hs ▸ Nat.add_lt_add_of_le_of_lt sc_from_ack_two (h_42 e hB)
  have hm := h l' m
  rw [eA, eB, tail_sum_additive_cone_pairing_decomposition, tail_sum_additive_cone_pairing_decomposition, tail_sum_of_single, tail_sum_of_single] at hm
  by_cases c1 : l' = l ∧ m + i ≤ k <;> by_cases c2 : l' = l ∧ m ≤ k'
  · rw [if_pos c1, if_pos c2] at hm; exact (add_le_add_iff_left t).1 hm
  · exact absurd ⟨c1.1, by omega⟩ c2
  · have : ¬m + i ≤ k := fun hh => c1 ⟨c2.1, hh⟩
    obtain rfl := c2.1
    rw [tail_sum_vanishes_beyond_threshold fun j' hj' => by simp [top' j' (by omega)]]; exact zero_le
  · rwa [if_neg c1, if_neg c2, zero_add, zero_add] at hm

end height_data_structure_ultrafilter_limit_independence

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def approx_condition_A (κ : ZMod (p ^ n)) (x y : divisibility_structure W n) : Prop :=
  ∀ E E', proper_analytic_action_data (pair_height_add E E') → x (fun ω => E ω + κ * E' ω) ⊞₂ y E' = x E ⊞₂ y E'

theorem independence_add_right {E E' : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data (pair_height_add E E')) (β : (ZMod (p ^ n))ˣ)
    (κ : ZMod (p ^ n)) : proper_analytic_action_data (pair_height_add (fun ω => β * E ω + κ * E' ω) E') :=
  hE.apply_equiv_x fun c => (Units.mulLeft β).trans (Equiv.addRight (κ * c))

theorem independence_add_scalar_multiple {E E' : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data (pair_height_add E E')) (κ : ZMod (p ^ n)) :
    proper_analytic_action_data (pair_height_add (fun ω => E ω + κ * E' ω) E') :=
  hE.add_shift fun c => κ * c

theorem approx_condition_A.smul {κ : ZMod (p ^ n)} {x y : divisibility_structure W n} (h : approx_condition_A κ x y) (t : ℝ≥0) :
    approx_condition_A κ (fun E => t • x E) fun E => t • y E :=
  fun E E' hE => by rw [← box_equivariant, ← box_equivariant, h E E' hE]

theorem approx_condition_A.mul {κ : ZMod (p ^ n)} {x y : divisibility_structure W n} (h : approx_condition_A κ x y) (χ : ZMod (p ^ n)) :
    approx_condition_A (κ * χ) x y := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have key : ∀ m : ℕ, approx_condition_A (κ * (m : ZMod (p ^ n))) x y := fun m => by
    induction m with
    | zero => intro E E' _; simp
    | succ m ih =>
      intro E E' hE
      have e : (fun ω => E ω + κ * ((m + 1 : ℕ) : ZMod (p ^ n)) * E' ω) =
          fun ω => E ω + κ * m * E' ω + κ * E' ω := by funext ω; push_cast; ring
      rw [e, h _ _ (independence_add_scalar_multiple hE (κ * m)), ih E E' hE]
  simpa using key χ.val

theorem approx_condition_A.congr {κ : ZMod (p ^ n)} {x y x' y' : divisibility_structure W n} (h : approx_condition_A κ x y)
    (hx : ∀ E, proper_analytic_action_data E → x' E = x E) (hy : ∀ E, proper_analytic_action_data E → y' E = y E) :
    approx_condition_A κ x' y' := fun E E' hE => by
  rw [hx _ (independence_add_scalar_multiple hE κ).prod_fst_x, hx _ hE.prod_fst_x, hy _ hE.snd]; exact h E E' hE

theorem shifted_le_one_iff_le {x y : divisibility_structure W n} : approx_condition_A 1 x y ↔ Le x y := by simp only [approx_condition_A, Le, one_mul]

theorem relation_on_G_sequences {l : ℝ} (T : algebraic_cocycle_data D n η l) (i : Fin 2) (χ : ZMod (p ^ n)) {j j' : ℕ}
    (hj : j ≤ n) (hj' : j' ≤ n) (h : j ≤ j' + i) :
    approx_condition_A ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (T.G j) (T.G j') := by
  have := i.2
  rcases le_or_gt j j' with j_eq_j_prime | j_eq_j_prime
  · rw [← one_mul ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ)]
    exact (shifted_le_one_iff_le.2 (T.G_monotone_in_A j j' j_eq_j_prime hj')).mul _
  · obtain rfl : j = j' + 1 := by omega
    rw [show (i : ℕ) = 1 by omega, pow_one]
    exact approx_condition_A.mul (fun L L' hL => T.shifted_proper_analytic j' (by omega) L L' hL) χ

variable [W.IsDense] (T : ∀ l : Λ, algebraic_cocycle_data D n η l) (h : valid_partition_condition_cone_pairing_decomposition p η Λ)

include h

omit T in
theorem shift_rearrangement {T : ∀ l : Λ, algebraic_cocycle_data D n η l} {E E' : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data (pair_height_add E E'))
    {x x' y y' : W.M.F} (hx : x ∈ span_membership_set T E) (hx' : x' ∈ span_membership_set T E) (hy : y ∈ span_membership_set T E')
    (hy' : y' ∈ span_membership_set T E') : (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  have c := fun {E₀ : saturation_set → ZMod (p ^ n)} (h₀ : proper_analytic_action_data E₀) {z} (hz : z ∈ span_membership_set T E₀) => membership_conditions h₀ h hz
  exact (pythagorean_indep_families hE.indep_2 (c hE.prod_fst_x hx).1 (c hE.prod_fst_x hx').1
    (c hE.prod_fst_x ((is_cone_pairing_decomposition T hE.prod_fst_x h).box _ hx _ hx')).1
    (c hE.prod_fst_x hx).2 (c hE.prod_fst_x hx').2 (c hE.snd hy).2 (c hE.snd hy').2).2.2.symm

open Classical in
theorem relation_on (i : Fin 2) (χ : ZMod (p ^ n)) {A B : Λ × Fin n → ℝ≥0}
    (hAB : ∀ l m, computable_list_tail A l (m + i) ≤ computable_list_tail B l m) :
    approx_condition_A ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (weighted_sum_from_family T A) (weighted_sum_from_family T B) := by
  refine induction_from_tail_bound (i : ℕ)
    (P := fun A B => approx_condition_A ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ) (weighted_sum_from_family T A) (weighted_sum_from_family T B)) ?_ ?_ ?_ ?_ hAB
  · intro A B A' B' hA hA' E E' hE
    have h1 := independence_add_scalar_multiple hE ((p : ZMod (p ^ n)) ^ (i : ℕ) * χ)
    rw [additive_cone_pairing_decomposition T h1.prod_fst_x h, additive_cone_pairing_decomposition T hE.snd h, additive_cone_pairing_decomposition T hE.prod_fst_x h,
      shift_rearrangement h h1 (weighted_sum_in T _ A) (weighted_sum_in T _ A') (weighted_sum_in T _ B) (weighted_sum_in T _ B'),
      hA E E' hE, hA' E E' hE,
      ← shift_rearrangement h hE (weighted_sum_in T _ A) (weighted_sum_in T _ A') (weighted_sum_in T _ B) (weighted_sum_in T _ B')]
  · intro B E E' _; rw [transform_zero_vanishes, transform_zero_vanishes]
  · intro l j t hj E E' _
    rw [transform_congruence_invariant T _ (E' := E) fun l' j' kernel_nonzero ω => ?_]
    obtain ⟨-, rfl⟩ : l' = l ∧ j' = j :=
      Prod.mk.inj (by by_contra c; exact kernel_nonzero (by simp [Pi.single_apply, c]))
    rw [show E ω + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * E' ω - E ω =
      (p : ZMod (p ^ n)) ^ (i : ℕ) * (χ * E' ω) by ring]
    exact (pow_dvd_pow _ (by omega)).mul_right _
  · intro l j j' t hj
    have := j.2; have := j'.2
    refine ((relation_on_G_sequences (T l) i χ (j := j + 1) (j' := j' + 1) (by omega) (by omega) (by omega)).smul
      t).congr (fun E hE => ?_) fun E hE => ?_
    · rw [single_support_cone_pairing_decomposition T hE h (l, j) fun q hq => by simp [Pi.single_apply, hq]]; simp
    · rw [single_support_cone_pairing_decomposition T hE h (l, j') fun q hq => by simp [Pi.single_apply, hq]]; simp

theorem reflexivity_of_Le (a : Λ × Fin n → ℝ≥0) : Le (weighted_sum_from_family T a) (weighted_sum_from_family T a) :=
  shifted_le_one_iff_le.1 (by simpa using relation_on T h 0 1 (A := a) (B := a) fun _ _ => le_rfl)

private def boundary_indicator (Λ : Finset ℝ) (n : ℕ) (ϱ : ℝ≥0) : Λ × Fin n → ℝ≥0 :=
  fun q => if (q.2 : ℕ) + 1 = n then ϱ else 0

theorem bound_by_scalar_of (a : Λ × Fin n → ℝ≥0) {ϱ : ℝ≥0} (ha : ∀ l, ∑ j, a (l, j) ≤ ϱ) :
    Le (weighted_sum_from_family T a) fun E => ϱ • gamma_condition W E := by
  rcases n with _ | k
  · intro E E' _; simp only [show a = 0 from funext fun q => q.2.elim0, transform_zero_vanishes]
  have hL : Le (weighted_sum_from_family T a) (weighted_sum_from_family T (boundary_indicator Λ (k + 1) ϱ)) := shifted_le_one_iff_le.1 (by
    simpa using relation_on T h 0 1 (A := a) (B := boundary_indicator Λ (k + 1) ϱ) fun l m => by
      by_cases hm : m ≤ k
      · refine (Finset.sum_le_sum fun j _ => ?_).trans ((ha l).trans ?_)
        · split_ifs <;> simp
        · simpa [boundary_indicator] using le_tail_sum (boundary_indicator Λ (k + 1) ϱ) l (j := Fin.last k) hm
      · rw [tail_sum_vanishes_beyond_threshold fun j hj => absurd j.2 (by omega)]; exact zero_le)
  intro E E' hE
  have fourier_parity : proper_analytic_action_data (pair_height_add (fun ω => E ω + E' ω) E') := hE.add_shift fun c => c
  have K := is_cone_pairing_decomposition T hE.snd h
  have hc : weighted_sum_from_family T (boundary_indicator Λ (k + 1) ϱ) E' = span_of_finset_pairwise Finset.univ fun l => ϱ • (T l).G (k + 1) E' := by
    show span_of_finset_pairwise Finset.univ
      (fun q : Λ × Fin (k + 1) => boundary_indicator Λ (k + 1) ϱ q • (T q.1).G (q.2 + 1) E') = _
    refine (K.finset_sum_embedding ⟨fun l => (l, Fin.last k), by intro _ _ e; exact (Prod.mk.inj e).1⟩
      (fun q => K.smul _ _ (g_j_in_cone T _ _ (by have := q.2.2; omega))) fun q hq => ?_).trans
      (finite_sum_congruence_scaled_grid_lattice_3 fun l _ => ?_)
    · have : (q.2 : ℕ) ≠ k := fun e => hq ⟨q.1, Prod.ext rfl (Fin.ext e.symm)⟩
      simp [boundary_indicator, this]
    · show (if ((Fin.last k : Fin (k + 1)) : ℕ) + 1 = k + 1 then ϱ else 0) • _ = _
      rw [if_pos (by simp)]; rfl
  have hF : ϱ • gamma_condition W E' = weighted_sum_from_family T (boundary_indicator Λ (k + 1) ϱ) E' ⊞₂ ϱ • complement_weight_element D (k + 1) η Λ E' := by
    rw [hc, ← sup_decomposition_of_W T hE.snd h, box_equivariant, scalar_mul_diameter]
  have hr : ϱ • complement_weight_element D (k + 1) η Λ E' ∈ span_membership_set T E' := K.smul _ _ ⟨_, .gen .def_complement_element⟩
  have bound_iterated := shift_rearrangement h fourier_parity (weighted_sum_in T _ a) (is_cone_pairing_decomposition T fourier_parity.prod_fst_x h).zero
    (weighted_sum_in T E' (boundary_indicator Λ (k + 1) ϱ)) hr
  have k_leq_R_bound := shift_rearrangement h hE (weighted_sum_in T _ a) (is_cone_pairing_decomposition T hE.prod_fst_x h).zero
    (weighted_sum_in T E' (boundary_indicator Λ (k + 1) ϱ)) hr
  simp only [op_zero_right, midpoint_zero_left] at bound_iterated k_leq_R_bound
  beta_reduce; rw [hF, bound_iterated, hL E E' hE, ← k_leq_R_bound]

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.cone_pairing_decomposition
