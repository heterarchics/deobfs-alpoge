import Proofs.frobenius_valuation_filtration
import Proofs.weighted_coefficient_norm
import Proofs.galois_valuation_descent
import Proofs.gauss_sum_transcendence_2

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.P
open MvPowerSeries almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.cell_lifting_data.T
variable {V : ValuationSubring ℂ} {p : ℕ}

def power_series_subring_of_valuation (V : ValuationSubring ℂ) (σ : Type) : Subring (MvPowerSeries σ ℂ) := (map V.subtype).range
theorem mem_power_series_subring_iff {σ : Type} {F : MvPowerSeries σ ℂ} : F ∈ power_series_subring_of_valuation V σ ↔ lifting_data_pade_approximation_main V F :=
  ⟨fun ⟨G, e⟩ a => e ▸ (coeff a G).2, fun h => ⟨fun a => ⟨_, h a⟩, rfl⟩⟩
theorem residue_map_on_power_series (V : ValuationSubring ℂ) (σ : Type) : ∃ r : power_series_subring_of_valuation V σ →+* MvPowerSeries σ (IsLocalRing.ResidueField V),
    ∀ F a, coeff a (r F) = IsLocalRing.residue V ⟨_, mem_power_series_subring_iff.1 F.2 a⟩ := by
  let e := RingEquiv.ofBijective (map (σ := σ) V.subtype).rangeRestrict ⟨fun F G h => MvPowerSeries.ext fun a =>
    Subtype.ext (congrArg (coeff a) (congrArg Subtype.val h)), RingHom.rangeRestrict_surjective _⟩
  refine ⟨(map (IsLocalRing.residue V)).comp e.symm.toRingHom, fun F a => ?_⟩
  obtain ⟨G, rfl⟩ := e.surjective F
  exact congrArg (fun H => IsLocalRing.residue V (coeff a H)) (e.symm_apply_apply G)
def truncated_composition_in_kernel (V : ValuationSubring ℂ) (σ : Type) := (residue_map_on_power_series V σ).choose
theorem residue_zero_iff_valuation_lt_one_etale_ring_hom (a : V) : IsLocalRing.residue V a = 0 ↔ V.valuation (a : ℂ) < 1 :=
  (IsLocalRing.residue_eq_zero_iff _).trans (V.valuation_lt_one_iff _)
theorem coeff_of_reduction {σ : Type} (F : power_series_subring_of_valuation V σ) (a) : coeff a (truncated_composition_in_kernel V σ F) = IsLocalRing.residue V ⟨_, mem_power_series_subring_iff.1 F.2 a⟩ :=
  (residue_map_on_power_series V σ).choose_spec F a
theorem reduction_eq_zero_iff {σ : Type} (F : power_series_subring_of_valuation V σ) : truncated_composition_in_kernel V σ F = 0 ↔ theta_function_properties_trace_identities_and_valuation_bounds V F.1 :=
  MvPowerSeries.ext_iff.trans (forall_congr' fun a => by rw [coeff_of_reduction, map_zero, residue_zero_iff_valuation_lt_one_etale_ring_hom])
section
variable {σ σ' K : Type} [CommRing K] {j : K →+* ℂ} {F G : MvPowerSeries σ ℂ}
theorem mem_integral_closure : F ∈ (map j).range ↔ ∀ a, coeff a F ∈ j.range :=
  ⟨fun ⟨G, e⟩ a => ⟨coeff a G, congrArg (coeff a) e⟩, fun h => ⟨fun a => (h a).choose, MvPowerSeries.ext fun a => (h a).choose_spec⟩⟩
theorem map_subst_commutes [Finite σ] {L : Type} [CommRing L] (j : K →+* L) {a : σ → MvPowerSeries σ' K} (z : ∀ s, constantCoeff (a s) = 0)
    (F : MvPowerSeries σ K) : map j (subst a F) = subst (fun s => map j (a s)) (map j F) :=
  map_subst (hasSubst_of_constantCoeff_zero z) F
theorem subst_preserves_map_range [Finite σ] (i : Function.Injective j) {a : σ → MvPowerSeries σ' ℂ} (z : ∀ s, constantCoeff (a s) = 0)
    (h : ∀ s, a s ∈ (map j).range) (k : F ∈ (map j).range) : subst a F ∈ (map j).range := by
  choose b e using h
  obtain ⟨F, rfl⟩ := k
  obtain rfl := funext e
  exact ⟨_, map_subst_commutes j (fun s => i ((z s).trans (map_zero j).symm)) F⟩
theorem pred_of_strong (h : theta_function_properties_trace_identities_and_valuation_bounds V F) : lifting_data_pade_approximation_main V F := fun a => (V.valuation_le_one_iff _).1 (h a).le
theorem map_subtype_zero_iff (F : MvPowerSeries σ V) : theta_function_properties_trace_identities_and_valuation_bounds V (map V.subtype F) ↔ map (IsLocalRing.residue V) F = 0 :=
  (MvPowerSeries.ext_iff.trans (forall_congr' fun a => residue_zero_iff_valuation_lt_one_etale_ring_hom (coeff a F))).symm
theorem strong_pred_sub [Finite σ] {a : σ → MvPowerSeries σ' ℂ} (z : ∀ s, constantCoeff (a s) = 0) (h : ∀ s, lifting_data_pade_approximation_main V (a s)) (k : theta_function_properties_trace_identities_and_valuation_bounds V F) :
    theta_function_properties_trace_identities_and_valuation_bounds V (subst a F) := by
  choose b e using fun s => mem_power_series_subring_iff.2 (h s)
  obtain ⟨F, rfl⟩ := mem_power_series_subring_iff.2 (pred_of_strong k)
  obtain rfl := funext e
  have z' : ∀ s, constantCoeff (b s) = 0 := fun s => Subtype.ext (z s)
  rw [← map_subst_commutes _ z', map_subtype_zero_iff, map_subst_commutes _ z', (map_subtype_zero_iff F).1 k, ← coe_substAlgHom (hasSubst_of_constantCoeff_zero fun s => by
    rw [constantCoeff_map, z', map_zero]), map_zero]
theorem strong_pred_mul_left (h : theta_function_properties_trace_identities_and_valuation_bounds V F) (k : lifting_data_pade_approximation_main V G) : theta_function_properties_trace_identities_and_valuation_bounds V (F * G) :=
  (reduction_eq_zero_iff ((⟨F, mem_power_series_subring_iff.2 (pred_of_strong h)⟩ : power_series_subring_of_valuation V σ) * ⟨G, mem_power_series_subring_iff.2 k⟩)).1 (by rw [map_mul, (reduction_eq_zero_iff _).2 h, zero_mul])
theorem residue_field_char_p_valuation_bound_substitution (hp : p.Prime) (lt : V.valuation p < 1) : CharP (IsLocalRing.ResidueField V) p :=
  (CharP.charP_iff_prime_eq_zero hp).2 (by rw [← map_natCast (IsLocalRing.residue V), residue_zero_iff_valuation_lt_one_etale_ring_hom]; simpa using lt)
theorem coeff_frobenius_valuation (hp : p.Prime) (lt : V.valuation p < 1) (h : lifting_data_pade_approximation_main V F) {J : σ →₀ ℕ} (d : J.degree = 1) :
    V.valuation (coeff J (F ^ p)) < 1 := by
  classical
  haveI := residue_field_char_p_valuation_bound_substitution hp lt
  haveI := Fact.mk hp
  haveI := charP_of_injective_ringHom (C_injective (σ := σ) (R := IsLocalRing.ResidueField V)) p
  refine (residue_zero_iff_valuation_lt_one_etale_ring_hom _).1 ((coeff_of_reduction ((⟨F, mem_power_series_subring_iff.2 h⟩ : power_series_subring_of_valuation V σ) ^ p) J).symm.trans ?_)
  rw [map_pow]
  generalize truncated_composition_in_kernel V σ ⟨F, mem_power_series_subring_iff.2 h⟩ = G
  rw [← add_sub_cancel (C (constantCoeff G)) G, add_pow_char, ← map_pow, map_add, coeff_C, if_neg (by rintro rfl; simp at d), zero_add]
  exact coeff_of_lt_order (lt_of_lt_of_le (by rw [d]; exact_mod_cast hp.one_lt) (le_order_pow_of_constantCoeff_eq_zero p (by simp)))
def E_ring_hom_W_to_O (V : ValuationSubring ℂ) := (algebraMap algebraic_closure_Q_in_C ℂ).comp (V.comap (algebraMap algebraic_closure_Q_in_C ℂ)).subtype
theorem valuation_subring_to_complex_injective : Function.Injective (E_ring_hom_W_to_O V) := Subtype.val_injective.comp Subtype.val_injective
theorem mem_relation_subalgebra : F ∈ (map (E_ring_hom_W_to_O V)).range ↔ lifting_data_pade_approximation_main V F ∧ ∀ a, coeff a F ∈ algebraic_closure_Q_in_C := mem_integral_closure.trans
  ⟨fun h => ⟨fun a => let ⟨y, e⟩ := h a; e ▸ y.2, fun a => let ⟨y, e⟩ := h a; e ▸ y.1.2⟩, fun h a => ⟨⟨⟨_, h.2 a⟩, h.1 a⟩, rfl⟩⟩
theorem unit_in_restricted_map_range (h : F ∈ (map (E_ring_hom_W_to_O V)).range) (u : V.valuation (constantCoeff F) = 1) : ∃ G ∈ (map (E_ring_hom_W_to_O V)).range, F * G = 1 := by
  obtain ⟨F, rfl⟩ := h
  obtain ⟨G, e⟩ := (isUnit_iff_constantCoeff.2 ((ValuationSubring.valuation_eq_one_iff _ (constantCoeff F)).2
    ((unit_mul_mem_iff _ (constantCoeff F).2).2 fun l => u.not_lt ((valuation_lt_one_iff_comap_valuation_lt_one V _ _).1 l)))).exists_right_inv
  exact ⟨_, ⟨G, rfl⟩, by rw [← map_mul, e, map_one]⟩
end
theorem p_prime_in_ring {n : ℕ} : n ≠ 0 → V.valuation n < 1 → ∃ p : ℕ, p.Prime ∧ V.valuation p < 1 := by
  induction n using Nat.recOnMul with
  | zero => exact fun h => absurd rfl h
  | one => simp
  | prime p h => exact fun _ l => ⟨p, h, l⟩
  | mul a b i j =>
    intro n l
    by_cases c : V.valuation a < 1
    · exact i (left_ne_zero_of_mul n) c
    · exact j (right_ne_zero_of_mul n) (by rwa [Nat.cast_mul, map_mul, (unit_mul_mem_iff V (natCast_mem V a)).2 c, one_mul] at l)
theorem main_result_valuation_bound_substitution : power_series_valuation_criterion_valuation_frobenius_approximation := by
  classical
  intro V r F d d0 q h
  obtain ⟨G, g⟩ : ∃ G : MvPowerSeries (Fin r) ℂ, ∀ a, coeff a G = if coeff a F ∈ V then coeff a F else 0 := ⟨fun a => _, fun _ => rfl⟩
  have g1 : G ∈ power_series_subring_of_valuation V _ := mem_power_series_subring_iff.2 fun a => by rw [g]; split_ifs with c; exacts [c, zero_mem _]
  by_contra n
  obtain ⟨a, e⟩ := exists_finsupp_eq_lexOrder_of_ne_zero (φ := F - G) fun z => n (sub_eq_zero.1 z ▸ mem_power_series_subring_iff.1 g1)
  obtain ⟨b, e'⟩ := exists_finsupp_eq_lexOrder_of_ne_zero d0
  have c0 := coeff_ne_zero_of_lexOrder e.symm
  have c1 : coeff a F ∉ V := fun c => c0 (by rw [map_sub, g, if_pos c, sub_self])
  have c2 : coeff a (F - G) = coeff a F := by rw [map_sub, g, if_neg c1, sub_zero]
  have k : ∀ n : ℕ, ∃ t : Fin r →₀ ℕ, lexOrder (d * (F - G) ^ n) = toLex t ∧ coeff t (d * (F - G) ^ n) = coeff b d * coeff a F ^ n := fun n => by
    induction n with
    | zero => exact ⟨b, by simpa using e', by simp⟩
    | succ n i =>
      obtain ⟨t, i, i'⟩ := i
      exact ⟨t + a, by rw [pow_succ, ← mul_assoc, lexOrder_mul, i, e]; rfl,
        by rw [pow_succ, ← mul_assoc, coeff_mul_of_add_lexOrder i e, i', c2, pow_succ, mul_assoc]⟩
  have al := (mem_algebraicClosure_iff.1 (q a).1).inv
  have l : V.valuation (coeff a F)⁻¹ < 1 := (normed_field_ideal_divisibility V).2 (.inr (by rwa [inv_inv]))
  obtain ⟨N, triangular_action_conditions, infinite_place_nat_eq_id⟩ := matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.valuation_lt_one_implies_natural_lt_one V al (inv_ne_zero (c2 ▸ c0)) l
  obtain ⟨p, hp, lt⟩ := p_prime_in_ring triangular_action_conditions infinite_place_nat_eq_id
  obtain ⟨n, s⟩ := valuation_power_decay hp V lt (mem_algebraicClosure_iff.1 (q b).2) al (coeff_ne_zero_of_lexOrder e'.symm) l
  obtain ⟨t, -, i⟩ := k n
  have : d * (F - G) ^ n ∈ power_series_subring_of_valuation V _ := by
    rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
    exact sum_mem fun i _ => by
      rw [← mul_assoc, ← mul_assoc]; exact mul_mem (mul_mem (mem_power_series_subring_iff.2 (h i)) (pow_mem (neg_mem g1) _)) (natCast_mem _ _)
  have := (V.valuation_le_one_iff _).2 (mem_power_series_subring_iff.1 this t)
  rw [i, map_mul, map_pow, ← le_div_iff₀ (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 (c2 ▸ c0))) n), one_div, ← inv_pow, ← map_inv₀] at this
  exact s.not_ge this
theorem exists_nonarchimedean_abs_val_extending_subring (hp : p.Prime) (lt : V.valuation p < 1) : ∃ v : AbsoluteValue algebraic_closure_Q_in_C ℝ, IsNonarchimedean v ∧
    ∀ a : algebraic_closure_Q_in_C, (v a ≤ 1 ↔ a.1 ∈ V) ∧ (v a < 1 ↔ V.valuation a.1 < 1) := by
  let w := V.valuation.comap (algebraMap algebraic_closure_Q_in_C ℂ)
  haveI : w.IsNontrivial := ⟨p, by simp [hp.ne_zero], by simpa [w] using lt.ne⟩
  obtain ⟨h⟩ := (Valuation.nonempty_rankOne_iff_mulArchimedean (v := w)).2 ⟨fun x y l => by
    obtain ⟨a, rfl⟩ := MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective _ x
    obtain ⟨b, rfl⟩ := MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective _ y
    change ∃ n : ℕ, w.restrict a ≤ w.restrict b ^ n
    replace l : 1 < w b := not_le.1 fun c => l.not_ge (w.restrict_le_one_iff.2 c)
    obtain rfl | a0 := eq_or_ne a 0
    · exact ⟨0, by simp⟩
    obtain ⟨n, s⟩ := valuation_power_decay hp V lt (mem_algebraicClosure_iff.1 a.2).inv (mem_algebraicClosure_iff.1 b.2).inv
      (inv_ne_zero fun z => a0 (Subtype.ext z)) (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ l)
    refine ⟨n, ?_⟩
    rw [← map_pow, w.restrict_le_iff, map_pow]
    rw [map_inv₀, map_inv₀, inv_pow] at s
    exact ((inv_lt_inv₀ (pow_pos (zero_lt_one.trans l) n) (zero_lt_iff.2 ((map_ne_zero w).2 a0))).1 s).le⟩
  let u := w.restrict.map h.hom' h.strictMono'.monotone
  have le_add_dup : ∀ a b, (u (a + b) : ℝ) ≤ max (u a : ℝ) (u b) := fun a b => by exact_mod_cast u.map_add a b
  refine ⟨⟨⟨fun a => u a, fun a b => by simp⟩, fun a => (u a).2, fun a => by simp, fun a b => (le_add_dup a b).trans
    (max_le_add_of_nonneg (u a).2 (u b).2)⟩, le_add_dup, fun a => ⟨?_, ?_⟩⟩
  · change ((h.hom' (w.restrict a) : NNReal) : ℝ) ≤ 1 ↔ _
    rw [NNReal.coe_le_one, ← map_one h.hom', h.strictMono'.le_iff_le, w.restrict_le_one_iff]; exact V.valuation_le_one_iff _
  · change ((h.hom' (w.restrict a) : NNReal) : ℝ) < 1 ↔ _
    rw [NNReal.coe_lt_one, ← map_one h.hom', h.strictMono'.lt_iff_lt, w.restrict_lt_one_iff]; rfl
theorem integral_element_valuation_bound_valuation_bound_substitution (hp : p.Prime) (lt : V.valuation p < 1) {n N : ℕ} {a : Fin n → MvPowerSeries (Fin n) ℂ} (a0 : ∀ s, constantCoeff (a s) = 0)
    (a1 : ∀ s, a s ∈ (map (E_ring_hom_W_to_O V)).range ∧ ∀ J, J.degree = 1 → V.valuation (coeff J (a s)) < 1) {ι : Type} [Fintype ι]
    {f : ι → MvPowerSeries (Fin n) ℂ} {A : ι → ι → MvPowerSeries (Fin n) ℂ} (f1 : ∀ i J, coeff J (f i) ∈ algebraic_closure_Q_in_C)
    (A1 : ∀ i j J, coeff J (A i j) ∈ algebraic_closure_Q_in_C ∧ p ^ N * coeff J (A i j) ∈ V) (e : ∀ i, f i = ∑ j, A i j * subst a (f j)) (i : ι)
    {S : Type} [CommRing S] (s : S →+* MvPowerSeries (Fin n) ℂ) (s1 : ∀ y, s y ∈ (map (E_ring_hom_W_to_O V)).range) (t : s.IsIntegralElem (f i)) :
    lifting_data_pade_approximation_main V (f i) := by
  obtain ⟨v, le_add_dup, boolean_component_weight⟩ := exists_nonarchimedean_abs_val_extending_subring hp lt
  let q := map (σ := Fin n) (algebraMap algebraic_closure_Q_in_C ℂ)
  have adjusted_quadratic_form : Function.Injective q := fun F G h => MvPowerSeries.ext fun J => Subtype.ext (congrArg (coeff J) h)
  have l : ∀ F : MvPowerSeries (Fin n) ℂ, (∀ J, coeff J F ∈ algebraic_closure_Q_in_C) → F ∈ q.range := fun F h => mem_integral_closure.2 fun J => ⟨⟨_, h J⟩, rfl⟩
  choose a' idempotent_commutes_with_a using fun s => l _ (mem_relation_subalgebra.1 (a1 s).1).2
  choose f' eval_shifted using fun i => l _ (f1 i)
  choose A' eA using fun i j => l _ fun J => (A1 i j J).1
  obtain rfl := funext idempotent_commutes_with_a
  obtain rfl := funext eval_shifted
  obtain rfl := funext₂ eA
  have z : ∀ s, constantCoeff (a' s) = 0 := fun s => Subtype.ext (a0 s)
  haveI : Finite {J : Fin n →₀ ℕ | J.degree = 1} := ((Finsupp.finite_of_degree_le (σ := Fin n) 1).subset fun J (h : J.degree = 1) => h.le).to_subtype
  obtain ⟨ε, h_radius_3, h_eps_prop_2⟩ : ∃ ε < 1, ∀ k : Fin n × {J : Fin n →₀ ℕ | J.degree = 1}, v (coeff k.2.1 (a' k.1)) ≤ ε := by
    obtain _ | _ := isEmpty_or_nonempty (Fin n × {J : Fin n →₀ ℕ | J.degree = 1})
    · exact ⟨0, one_pos, isEmptyElim⟩
    · obtain ⟨k, h⟩ := Finite.exists_max fun k : Fin n × {J : Fin n →₀ ℕ | J.degree = 1} => v (coeff k.2.1 (a' k.1))
      exact ⟨_, (boolean_component_weight _).2.2 ((a1 _).2 _ k.2.2), h⟩
  have p0 : 0 < v (p ^ N) := v.pos (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero))
  obtain ⟨P, poly_q, lie_adjoint_and_bilinear_forms⟩ := t
  obtain ⟨Q, Q_nonneg_diagonal, -, bad_prime_condition⟩ := Polynomial.lifts_and_natDegree_eq_and_monic ((Polynomial.lifts_iff_coeff_lifts (f := q) (P.map s)).2
    fun k => by rw [Polynomial.coeff_map]; exact l _ (mem_relation_subalgebra.1 (s1 _)).2) (poly_q.map s)
  refine fun J => (boolean_component_weight _).1.1 (monic_poly_eval_zero_val_bound le_add_dup (fun ρ h0 h1 => (implicit_function_weighted_bound le_add_dup h0 h1 z h_radius_3 (fun s J => ⟨(boolean_component_weight _).1.2 ((mem_relation_subalgebra.1 (a1 s).1).1 J),
    fun d => h_eps_prop_2 (s, ⟨J, d⟩)⟩) (C := 1 / v (p ^ N)) (A := A') (fun i j J => (le_div_iff₀' p0).2 (by
      rw [← map_mul]; exact (boolean_component_weight _).1.2 (by push_cast; exact (A1 i j J).2))) fun i => adjusted_quadratic_form ((e i).trans (by
        simp only [map_sum, map_mul, q, map_subst_commutes _ z]))).imp fun _ h => h i) bad_prime_condition (fun k J => (boolean_component_weight _).1.2 ?_) (adjusted_quadratic_form ?_) J)
  · have := (mem_relation_subalgebra.1 (s1 (P.coeff k))).1 J
    rwa [← Polynomial.coeff_map, ← Q_nonneg_diagonal, Polynomial.coeff_map] at this
  · rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map, Q_nonneg_diagonal, Polynomial.eval_map, lie_adjoint_and_bilinear_forms, map_zero]

end almost_complex_lattice_automorphic.valuation_frobenius_approximation.P
