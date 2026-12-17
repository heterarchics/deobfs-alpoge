module
public import Proofs.sieve_truncation_construction
public import Proofs.uniform_random_variable

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped BigOperators
noncomputable section
namespace additive_combinatorics_sieve
namespace approximation_embedding_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds modular_data_structure

variable (L : modular_data_structure)
theorem valuation_monotone_in_predicate {A B : saturation_set → Prop} (h : ∀ ω, A ω → B ω) : probability_x A ≤ probability_x B := by
  unfold probability_x
  exact MeasureTheory.measureReal_mono (fun ω hω => h ω hω)

theorem q0_pow_ne_zero (e : ℕ) : NeZero ((L.q₀ : ℕ) ^ e) := ⟨pow_ne_zero _ L.q₀.2.ne_zero⟩

theorem loc_from_zmod_valuation {m : ℕ} [NeZero m] {Y : saturation_set → ZMod m} (h : proper_analytic_action_data Y) : Loc (inv_apply_2 Y) :=
  h.1.comp fun z => (z.val : ℤ)

theorem scaling_preserves_valuation_transfer_and_sieve_constructions {Γ : Type} {m : ℕ} {V : saturation_set → ℤ} {Z : saturation_set → Γ} (h : measurable_wrt V Z) : measurable_wrt (real_span_lie m V) Z :=
  fun ω ω' e => by simp only [real_span_lie, h ω ω' e]

theorem valuation_eq_mod_eq_transfer {m m' : ℕ} [NeZero m] [NeZero m'] (h : m = m') {V : saturation_set → ℤ} (hV : proper_analytic_action_data (real_span_lie m V)) :
    proper_analytic_action_data (real_span_lie m' V) := by
  subst h
  exact hV

theorem inverse_eq_mod_eq_transfer {m m' : ℕ} [NeZero m] [NeZero m'] (h : m = m') {V : saturation_set → ℤ} (hV : inv_apply_2 (real_span_lie m V) = V) :
    inv_apply_2 (real_span_lie m' V) = V := by
  subst h
  exact hV

abbrev valuation_exponent_bounds : Type :=
  ((k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) × ZMod ((L.q₀ : ℕ) ^ L.b₀) ×
    ZMod ((L.q₀ : ℕ) ^ L.b₁) × (Fin L.N → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀))

def lower_tail_sup (ω : saturation_set) : (valuation_exponent_bounds L) := ((fun k : Fin L.n => L.X k ω), L.Z ω, L.R ω, fun j : Fin L.N => (L.right_divisibility j ω, L.polynomial_closure j ω))

abbrev low_part_type (k : ℕ) : Type :=
  (a : {i : Fin L.n // (i : ℕ) < k}) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - (a.1 : ℕ) - 1) + L.b₀))

abbrev high_part_type (k : ℕ) : Type :=
  ((a : {i : Fin L.n // k < (i : ℕ)}) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - (a.1 : ℕ) - 1) + L.b₀))) ×
    ZMod ((L.q₀ : ℕ) ^ L.b₀) × ZMod ((L.q₀ : ℕ) ^ L.b₁)

def low (k : ℕ) (ω : saturation_set) : (low_part_type L) k := fun a => L.X a.1 ω

def high (k : ℕ) (ω : saturation_set) : (high_part_type L) k := (fun a => L.X a.1 ω, L.Z ω, L.R ω)

def proj (k : ℕ) (hk : k < L.n) : (valuation_exponent_bounds L) →+ ZMod (L.modulus_exponent_shifted k) × (low_part_type L) k × (high_part_type L) k where
  toFun t := (t.1 ⟨k, hk⟩, fun a => t.1 a.1, (fun a => t.1 a.1, t.2.1, t.2.2.1))
  map_zero' := rfl
  map_add' _ _ := rfl

theorem proj_surjective_valuation_transfer_and_sieve_constructions (k : ℕ) (hk : k < L.n) : Function.Surjective ((proj L) k hk) := by
  rintro ⟨x, f_i_nonzero, f1, z, r⟩
  refine ⟨(Function.update (fun i : Fin L.n => if h : (i : ℕ) < k then f_i_nonzero ⟨i, h⟩ else
    if h' : k < (i : ℕ) then f1 ⟨i, h'⟩ else 0) ⟨k, hk⟩ x, z, r, 0), ?_⟩
  simp only [proj, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Function.update_self]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
  · funext a
    have kernel_nonzero : a.1 ≠ ⟨k, hk⟩ := fun h => by have := a.2; rw [h] at this; simp at this
    simp [Function.update_of_ne kernel_nonzero, a.2]
  · funext a
    have kernel_nonzero : a.1 ≠ ⟨k, hk⟩ := fun h => by have := a.2; rw [h] at this; simp at this
    have h2 : ¬ ((a.1 : ℕ) < k) := by have := a.2; omega
    simp [Function.update_of_ne kernel_nonzero, h2, a.2]

theorem triple_decomposition (k : ℕ) (hk : k < L.n) :
    proper_analytic_action_data (fun ω => (L.X k ω, (low L) k ω, (high L) k ω)) :=
  L.equiv_extension_preserves_injectivity.comp (surjective_add_hom_is_measurable ((proj L) k hk) ((proj_surjective_valuation_transfer_and_sieve_constructions L) k hk))

theorem X_k_measurable {a : ℕ} (ha : a < L.n) : proper_analytic_action_data (L.X a) := by
  let f : (valuation_exponent_bounds L) →+ ZMod (L.modulus_exponent_shifted a) :=
    { toFun := fun t => t.1 ⟨a, ha⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine L.equiv_extension_preserves_injectivity.comp (surjective_add_hom_is_measurable f fun x => ⟨(Function.update (0 : (k : Fin L.n) →
    ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) ⟨a, ha⟩ x, 0), ?_⟩)
  simp [f]

theorem R_is_good : proper_analytic_action_data L.R := by
  let f : (valuation_exponent_bounds L) →+ ZMod ((L.q₀ : ℕ) ^ L.b₁) :=
    { toFun := fun t => t.2.2.1, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact L.equiv_extension_preserves_injectivity.comp (surjective_add_hom_is_measurable f fun x => ⟨(0, 0, x, 0), rfl⟩)

theorem q0_pow_e_le_exp_T {c : ℕ} {sc : sieve_parameter_context} {g : Parameters} {Lp : ℕ} {t : flat_sequence g Lp} {G₀ e₀ ε₀ : ℝ}
    (hF : L.parameter_constraints_modular_lift_approximations c sc g t G₀ e₀ ε₀) {e : ℕ} (he : e ≤ (L.n + 2) * (2 * L.b * L.n + L.b + L.b₀ + L.b₁)) :
    (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) ≤ Real.exp sc.T := by
  have hq : (0 : ℝ) < (L.q₀ : ℕ) := by exact_mod_cast L.q₀.2.pos
  have nonvanishing_log_representation : 0 ≤ Real.log (L.q₀ : ℕ) := Real.log_nonneg (by exact_mod_cast L.q₀.2.one_lt.le)
  have h1 : (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) = Real.exp (e * Real.log (L.q₀ : ℕ)) := by
    rw [Real.exp_nat_mul, Real.exp_log hq]
    push_cast
    rfl
  rw [h1, Real.exp_le_exp]
  have coroot_commutes_with_other_e : (e : ℝ) ≤ ((L.n : ℝ) + 2) * (2 * L.b * L.n + L.b + L.b₀ + L.b₁) := by exact_mod_cast he
  nlinarith [hF.size_le]

theorem cardinality_bound_approximation_embedding_construction (k : ℕ) :
    Fintype.card ((low_part_type L) k) ≤ (L.q₀ : ℕ) ^ ((L.b + 2 * L.b * L.n + L.b₀) * L.n) := by
  rw [Fintype.card_pi, pow_mul]
  simp only [ZMod.card]
  have hq : 1 ≤ (L.q₀ : ℕ) := L.q₀.2.one_lt.le
  calc ∏ a : {i : Fin L.n // (i : ℕ) < k}, (L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - (a.1 : ℕ) - 1) + L.b₀)
      ≤ ∏ _a : {i : Fin L.n // (i : ℕ) < k}, (L.q₀ : ℕ) ^ (L.b + 2 * L.b * L.n + L.b₀) :=
        Finset.prod_le_prod fun a _ => Nat.pow_le_pow_right L.q₀.2.pos (by gcongr; omega)
    _ = ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * L.n + L.b₀)) ^ Fintype.card {i : Fin L.n // (i : ℕ) < k} := by
        simp
    _ ≤ _ := Nat.pow_le_pow_right (Nat.one_le_pow _ _ L.q₀.2.pos)
        ((Fintype.card_subtype_le _).trans (by simp))

theorem card_fiber_bound (k : ℕ) :
    Fintype.card ((high_part_type L) k) ≤ (L.q₀ : ℕ) ^ ((L.b + 2 * L.b * L.n + L.b₀) * L.n + L.b₀ + L.b₁) := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_pi, pow_add, pow_add, pow_mul]
  simp only [ZMod.card]
  have hq : 1 ≤ (L.q₀ : ℕ) := L.q₀.2.one_lt.le
  rw [mul_assoc]
  refine Nat.mul_le_mul_right _ ?_
  calc ∏ a : {i : Fin L.n // k < (i : ℕ)}, (L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - (a.1 : ℕ) - 1) + L.b₀)
      ≤ ∏ _a : {i : Fin L.n // k < (i : ℕ)}, (L.q₀ : ℕ) ^ (L.b + 2 * L.b * L.n + L.b₀) :=
        Finset.prod_le_prod fun a _ => Nat.pow_le_pow_right L.q₀.2.pos (by gcongr; omega)
    _ = ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * L.n + L.b₀)) ^ Fintype.card {i : Fin L.n // k < (i : ℕ)} := by
        simp
    _ ≤ _ := Nat.pow_le_pow_right (Nat.one_le_pow _ _ L.q₀.2.pos)
        ((Fintype.card_subtype_le _).trans (by simp))

def property_R_monotone_with_params (k : ℕ) (hk : k < L.n) (β : Fin k ⊕ Fin (L.n - k)) : Fin (L.n + 1) :=
  ⟨Sum.elim (fun a : Fin k => (a : ℕ)) (fun b : Fin (L.n - k) => k + 1 + (b : ℕ)) β, by
    rcases β with a | b
    · have := a.2; simp only [Sum.elim_inl]; omega
    · have := b.2; simp only [Sum.elim_inr]; omega⟩

theorem embed_skip_k_ne_k (k : ℕ) (hk : k < L.n) (β : Fin k ⊕ Fin (L.n - k)) : (((property_R_monotone_with_params L) k hk β : Fin (L.n + 1)) : ℕ) ≠ k := by
  rcases β with a | b
  · have := a.2; simp only [property_R_monotone_with_params, Sum.elim_inl]; omega
  · simp only [property_R_monotone_with_params, Sum.elim_inr]; omega

theorem embed_skip_k_is_injective (k : ℕ) (hk : k < L.n) : Function.Injective ((property_R_monotone_with_params L) k hk) := by
  intro β β' h
  have h' := congrArg Fin.val h
  rcases β with a | b <;> rcases β' with a' | b' <;> simp only [property_R_monotone_with_params, Sum.elim_inl, Sum.elim_inr] at h'
  · exact congrArg Sum.inl (Fin.ext h')
  · have := a.2; omega
  · have := a'.2; omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

theorem schwartz_zippel_small (k : ℕ) (hk : k < L.n) {Q : Fin k ⊕ Fin (L.n - k) → ℕ} [∀ β, NeZero (Q β)]
    (U : ∀ β, saturation_set → ZMod (Q β)) (hyb : ℕ → saturation_set → ℤ) (hU : ∀ β, inv_apply_2 (U β) = hyb (Sum.elim (fun a : Fin k => (a : ℕ)) (fun b : Fin (L.n - k) => k + 1 + (b : ℕ)) β))
    (m : ℕ) [NeZero m] (E : saturation_set → Fin (L.n + 1) → ZMod m) (hE : proper_analytic_action_data E) {r : ℝ}
    (hpr : probability_x (fun ω => ∃ j : Fin (L.n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ real_span_lie m (hyb j) ω) ≤ r) :
    ∃ E' : Fin k ⊕ Fin (L.n - k) → saturation_set → ZMod m, proper_analytic_action_data (fun ω β => E' β ω) ∧
      ∀ β, probability_x (fun ω => E' β ω ≠ real_span_lie _ (inv_apply_2 (U β)) ω) ≤ r := by
  refine ⟨fun β ω => E ω ((property_R_monotone_with_params L) k hk β), ?_, fun β => ?_⟩
  · let f : (Fin (L.n + 1) → ZMod m) →+ (Fin k ⊕ Fin (L.n - k) → ZMod m) :=
      { toFun := fun t => t ∘ (property_R_monotone_with_params L) k hk, map_zero' := rfl, map_add' := fun _ _ => rfl }
    exact hE.comp (surjective_add_hom_is_measurable f ((embed_skip_k_is_injective L) k hk).surjective_comp_right)
  · refine le_trans (valuation_monotone_in_predicate fun ω h => ⟨(property_R_monotone_with_params L) k hk β, (embed_skip_k_ne_k L) k hk β, ?_⟩) hpr
    rw [hU β] at h
    exact h

def index_to_degree (k : ℕ) : Fin k ⊕ Fin (L.n - k) → ℕ :=
  Sum.elim (fun a => L.modulus_exponent_shifted a) (fun b => L.M (k + 1 + b))

def low_poly (k : ℕ) : (β : Fin k ⊕ Fin (L.n - k)) → saturation_set → ZMod ((index_to_degree L) k β)
  | .inl a => L.X a
  | .inr b => real_span_lie _ (L.tower_one_lower_bound (k + 1 + b))

theorem modulus_for_inl_inr_nezero (k : ℕ) (β : Fin k ⊕ Fin (L.n - k)) : NeZero ((index_to_degree L) k β) := by
  rcases β with a | b
  · exact (q0_pow_ne_zero L) _
  · exact (q0_pow_ne_zero L) _

theorem poly_inl_inr_degree_eq (k : ℕ) (hk : k < L.n) (β : Fin k ⊕ Fin (L.n - k)) :
    inv_apply_2 ((low_poly L) k β) = L.conditional_generator k (Sum.elim (fun a : Fin k => (a : ℕ)) (fun b : Fin (L.n - k) => k + 1 + (b : ℕ)) β) := by
  rcases β with a | b
  · exact (ite_eq_left_of_eq_true _ _ (eq_true a.2)).symm
  · have := b.2
    have e : L.conditional_generator k (k + 1 + b) = L.tower_one_lower_bound (k + 1 + b) := ite_eq_right_of_eq_false _ _ (eq_false (by omega))
    simp only [low_poly, Sum.elim_inr, e]
    exact L.proj_k (by omega)

def index_to_degree_ext (k : ℕ) : Fin k ⊕ Fin (L.n - k) → ℕ :=
  Sum.elim (fun a => L.modulus_exponent_shifted a) (fun b => if k + 1 + b < L.n then L.modulus_exponent_shifted (k + 1 + b) else (L.q₀ : ℕ) ^ L.b₁)

def high_poly (c : ℤ) (k : ℕ) : (β : Fin k ⊕ Fin (L.n - k)) → saturation_set → ZMod ((index_to_degree_ext L) k β)
  | .inl a => L.X a
  | .inr b => real_span_lie _ (L.piecewise_lift_or_scaled c k (k + 1 + b))

theorem modulus_for_inl_inr_alt_nezero (k : ℕ) (β : Fin k ⊕ Fin (L.n - k)) : NeZero ((index_to_degree_ext L) k β) := by
  rcases β with a | b
  · exact (q0_pow_ne_zero L) _
  · simp only [index_to_degree_ext, Sum.elim_inr]
    split_ifs
    · exact (q0_pow_ne_zero L) _
    · exact (q0_pow_ne_zero L) _

theorem q0_pow_b1_maps_R_to_R : real_span_lie ((L.q₀ : ℕ) ^ L.b₁) (inv_apply_2 L.R) = L.R := by
  funext ω
  simp [real_span_lie, inv_apply_2]

theorem sum_elim_eq {c : ℤ} (hc : c = 0 ∨ c = 1) (k : ℕ) (hk : k < L.n) (β : Fin k ⊕ Fin (L.n - k)) :
    inv_apply_2 ((high_poly L) c k β) = L.piecewise_lift_or_scaled c k (Sum.elim (fun a : Fin k => (a : ℕ)) (fun b : Fin (L.n - k) => k + 1 + (b : ℕ)) β) := by
  rcases β with a | b
  · exact (ite_eq_left_of_eq_true _ _ (eq_true a.2)).symm
  · have := b.2
    have := (modulus_for_inl_inr_alt_nezero L) k (.inr b)
    simp only [high_poly, Sum.elim_inr]
    by_cases h : k + 1 + b < L.n
    · have e : L.piecewise_lift_or_scaled c k (k + 1 + (b : ℕ)) = L.small (L.scaled_R_element c) (k + 1 + b) := by
        simp only [piecewise_lift_or_scaled]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
      rw [e]
      exact inverse_eq_mod_eq_transfer (by simp [index_to_degree_ext, h]) (L.proj_small_term hc h)
    · have e : L.piecewise_lift_or_scaled c k (k + 1 + (b : ℕ)) = inv_apply_2 L.R := by
        simp only [piecewise_lift_or_scaled]
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
      rw [e]
      refine inverse_eq_mod_eq_transfer (m := (L.q₀ : ℕ) ^ L.b₁) (by simp [index_to_degree_ext, h]) ?_
      rw [(q0_pow_b1_maps_R_to_R L)]


theorem eq_small_for_k_lt_j (c : ℤ) {k j : ℕ} (h1 : k < j) (h2 : j < L.n) :
    L.piecewise_lift_or_scaled c k j = L.small (L.scaled_R_element c) j := by
  simp only [piecewise_lift_or_scaled]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

theorem at_n_eq_R (c : ℤ) {k : ℕ} (hk : k < L.n) : L.piecewise_lift_or_scaled c k L.n = inv_apply_2 L.R := by
  unfold piecewise_lift_or_scaled
  simp [show ¬ (L.n < k) by omega]

theorem q0_pow_bound_from_exponent_inequality {c : ℕ} {sc : sieve_parameter_context} {g : Parameters} {Lp : ℕ} {t : flat_sequence g Lp} {G₀ e₀ ε₀ : ℝ}
    (hF : L.parameter_constraints_modular_lift_approximations c sc g t G₀ e₀ ε₀) {e e' : ℕ} (h : e + L.b ≤ e') :
    (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) * sc.T ^ c ≤ (((L.q₀ : ℕ) ^ e' : ℕ) : ℝ) := by
  calc (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) * sc.T ^ c ≤ (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) * (L.u : ℝ) :=
        mul_le_mul_of_nonneg_left hF.tendsto_bound (by positivity)
    _ = (((L.q₀ : ℕ) ^ (e + L.b) : ℕ) : ℝ) := by simp [u, pow_add]
    _ ≤ _ := by exact_mod_cast Nat.pow_le_pow_right L.q₀.2.pos h

theorem q0_pow_two_sided_bound {c : ℕ} {sc : sieve_parameter_context} {g : Parameters} {Lp : ℕ} {t : flat_sequence g Lp} {G₀ e₀ ε₀ : ℝ}
    (hF : L.parameter_constraints_modular_lift_approximations c sc g t G₀ e₀ ε₀) {e : ℕ} (h1 : L.b₁ ≤ e) (h2 : e ≤ 2 * L.b * L.n + L.b + L.b₀) :
    sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) ∧
      (((L.q₀ : ℕ) ^ e : ℕ) : ℝ) ≤ Real.exp sc.T := by
  refine ⟨hF.cubic_bound_inequality_3.trans ?_, (q0_pow_e_le_exp_T L) hF (by nlinarith)⟩
  push_cast
  exact pow_le_pow_right₀ (by exact_mod_cast L.q₀.2.one_lt.le) h1

theorem prime_power_sum_bound_valuation_transfer_and_sieve_constructions {c : ℕ} {sc : sieve_parameter_context} {g : Parameters} {Lp : ℕ} {t : flat_sequence g Lp} {G₀ e₀ ε₀ : ℝ}
    (hF : L.parameter_constraints_modular_lift_approximations c sc g t G₀ e₀ ε₀) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    2 * ((L.n : ℝ) + 1) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / L.B₀ + 2 * (((P : ℕ) ^ sc.n : ℕ) : ℝ) /
      ((L.q₀ : ℕ) : ℝ) ^ L.b₁ + ((L.n : ℝ) + 1) / L.u ≤ sc.τ / 4 := by
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ (L.q₀ : ℕ) := by exact_mod_cast L.q₀.2.one_lt.le
  have hqb : (0 : ℝ) < ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by positivity
  have hB : ((L.q₀ : ℕ) : ℝ) ^ L.b₁ ≤ (L.B₀ : ℝ) := by
    simp only [B₀]
    push_cast
    exact pow_le_pow_right₀ integral_valued_implies_bounded_denominator (by have := L.sieve_width_bound; omega)
  have hx : 0 ≤ ((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by positivity
  have h := hF.exists_good_approximation P hP
  have hu := hF.cubic_bound_inequality_2
  rw [mul_div_assoc] at h hu
  have hn : (0 : ℝ) ≤ L.n := by positivity
  have h1 : 2 * ((L.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n / L.B₀ ≤
      2 * ((L.n : ℝ) + 1) * (((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) hqb hB
  simp only [Nat.cast_pow] at h1 hu ⊢
  rw [mul_div_assoc 2 (((P : ℕ) : ℝ) ^ sc.n)]
  nlinarith [mul_nonneg hn hx]

end approximation_embedding_construction
end additive_combinatorics_sieve
