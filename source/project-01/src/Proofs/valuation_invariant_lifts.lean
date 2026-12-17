import Proofs.ring_hom_quadratic_form
import Proofs.injective_polynomial_tuple
set_option autoImplicit false

namespace height_chain_conjectures.C
open E291425 MvPolynomial
noncomputable section
variable {K : Type} [Field K] [CharZero K]
abbrev alg_closure (K : Type) [Field K] : Type := AlgebraicClosure K
def up {ι : Type} (x : ι → K) : ι → alg_closure K := fun i => algebraMap K _ (x i)
def compatible_norm_map_structure (P : valuation_ring_structure (alg_closure K) 2) (σ : alg_closure K ≃ₐ[K] alg_closure K) (τ : P.Φ →+* P.Φ) : Prop :=
  (∀ a, τ (algebraMap (alg_closure K) P.Φ a) = algebraMap (alg_closure K) P.Φ (σ a)) ∧ ∀ j, τ (P.y j) = P.y j
def is_eigenform_under_fixing_subgroup (P : valuation_ring_structure (alg_closure K) 2) : Prop := ∀ σ, ∃ τ, compatible_norm_map_structure P σ τ
def stabilizer_of_fixed_point (P : valuation_ring_structure (alg_closure K) 2) (v : surjective_valuation_structure (alg_closure K) P.Φ) : Prop := ∀ σ τ, compatible_norm_map_structure P σ τ → ∀ u, v.to_fin_conversion (τ u) = v.to_fin_conversion u
def FiniteDimAlgebraicClosure (P : valuation_ring_structure (alg_closure K) 2) (O : surjective_valuation_structure (alg_closure K) P.Φ) (x : P.Φ) : Prop := is_minimal_regular_neg O x ∧ ∀ σ τ, compatible_norm_map_structure P σ τ → τ x = x
def Val (P : valuation_ring_structure (alg_closure K) 2) (x : P.Φ) (v : surjective_valuation_structure (alg_closure K) P.Φ) (c : K) : Prop :=
  v.valuation_bound_by_exp (x - algebraMap (alg_closure K) P.Φ (algebraMap K _ c)) 1
variable {P P' : valuation_ring_structure (alg_closure K) 2} {σ : alg_closure K ≃ₐ[K] alg_closure K} {τ : P.Φ →+* P.Φ} {v O : surjective_valuation_structure (alg_closure K) P.Φ} {x : P.Φ}

section
omit [CharZero K]
theorem subfield_is_full (S : Subfield P.Φ) (h1 : ∀ a, algebraMap (alg_closure K) P.Φ a ∈ S) (h2 : ∀ j, P.y j ∈ S) (u : P.Φ) : u ∈ S :=
  (IntermediateField.adjoin_le_iff (T := S.toIntermediateField h1)).2 (Set.range_subset_iff.2 h2) (P.gen.ge trivial)
theorem compatible_norm_map_structure.adjoin_surjectivity (h : compatible_norm_map_structure P σ τ) : Function.Surjective τ :=
  subfield_is_full τ.fieldRange (fun a => ⟨_, (h.1 _).trans (congrArg _ (σ.apply_symm_apply a))⟩) fun j => ⟨_, h.2 j⟩
def compatible_norm_map_structure.prime_subgroup (h : compatible_norm_map_structure P σ τ) (v : surjective_valuation_structure (alg_closure K) P.Φ) : surjective_valuation_structure (alg_closure K) P.Φ :=
  ⟨v.val.comap τ, v.surj.comp h.adjoin_surjectivity, fun c hc => (congrArg v.val (h.1 c)).trans (v.const _ ((map_ne_zero σ).2 hc))⟩
theorem stabilizer_of_fixed_point.upper_tail_sup (h : stabilizer_of_fixed_point P v) (t : compatible_norm_map_structure P σ τ) (u : P.Φ) (n : ℤ) : v.valuation_bound_by_exp (τ u) n ↔ v.valuation_bound_by_exp u n := by
  rw [v.le_valuation_iff_general, v.le_valuation_iff_general, h σ τ t, map_eq_zero]
theorem compatible_norm_map_structure.aeval (h : compatible_norm_map_structure P σ τ) (F : MvPolynomial (Fin 3) K) :
    τ (aeval P.y (map (algebraMap K (alg_closure K)) F)) = aeval P.y (map (algebraMap K (alg_closure K)) F) := by
  induction F using MvPolynomial.induction_on with
  | C a => rw [map_C, aeval_C, h.1, σ.commutes]
  | add p q a b => simp only [map_add, a, b]
  | mul_X p i a => simp only [map_mul, map_X, aeval_X, a, h.2]
theorem unique_valuation_extension_valuation_homogeneous_polynomials_3 {p : Fin 3 → K} (h : v.special_inverse_set P.y (up p)) (u : ∀ w : surjective_valuation_structure (alg_closure K) P.Φ, w.special_inverse_set P.y (up p) → w = v) :
    stabilizer_of_fixed_point P v := fun σ τ t a => by
  obtain ⟨h0, c, hc⟩ := h
  obtain ⟨c, rfl⟩ := t.adjoin_surjectivity c
  refine congrArg (surjective_valuation_structure.to_fin_conversion · a) (u (t.prime_subgroup v) ⟨h0, c, fun i => ?_⟩)
  change v.valuation_bound_by_exp (τ _) 1
  rw [map_sub, map_mul, t.1, t.2, up, σ.commutes]
  exact hc i
theorem valuation_root_uniqueness {c c' : alg_closure K} (h : v.valuation_bound_by_exp (x - algebraMap _ P.Φ c) 1) (h' : v.valuation_bound_by_exp (x - algebraMap _ P.Φ c') 1) : c = c' := by
  have h1 := h'.sub_2 h
  rwa [sub_sub_sub_cancel_left, ← map_sub, v.algebraMap_val_ge_one_iff_eq_zero, sub_eq_zero] at h1
end

theorem independent_valuations_exist {ι : Type} (t : Finset ι) (p : ι → Fin 3 → K) (ht : P.e * P.e < t.card)
    (hx : ∀ i j, ∀ c : alg_closure K, up (p i) = c • up (p j) → i = j)
    (h : ∀ j ∈ t, ∃ v : surjective_valuation_structure (alg_closure K) P.Φ, v.special_inverse_set P.y (up (p j))) : is_eigenform_under_fixing_subgroup P := fun σ => by
  obtain ⟨τ, a, b⟩ := hom P ((algebraMap _ P.Φ).comp (σ : alg_closure K →+* alg_closure K)) P.y (by
    rw [← eval₂_map]
    refine aeval_vanishing_from_many_roots P (P.minimal_poly_irreducible.2.map _) t _ ht hx fun j hj => ⟨?_, h j hj⟩
    obtain ⟨v, ratio_le_sum_cross⟩ := h j hj
    have h1 := (ratio_le_sum_cross.valuation_pull_scaled P.minimal_poly_irreducible.2).1 ((surjective_valuation_structure.valuation_pull_scaled P.minimal_poly_irreducible.2).2 (by
      rw [(P.aeval_pull_iff P.minimal_poly_irreducible.2).2 dvd_rfl]; exact v.zero_all _))
    have h2 := MvPolynomial.map_eval (σ : alg_closure K →+* alg_closure K) (up (p j)) P.H
    rw [h1, map_zero, show (σ : alg_closure K →+* alg_closure K) ∘ up (p j) = up (p j) from funext fun i => σ.commutes _] at h2
    exact h2.symm) fun c x => generators_not_proportional P c fun j => σ (x j)
  exact ⟨τ, a, fun j => by rw [b, P.one, inv_one, one_mul]⟩

theorem coefficient_existence (hO : stabilizer_of_fixed_point P O) (h : is_minimal_regular_neg O x) {m : ℕ} (hm : -(m : ℤ) ≤ O.to_fin_conversion x) (S : Finset (surjective_valuation_structure (alg_closure K) P.Φ))
    (hS : O ∉ S) (hn : m * 1 < S.card) (hF : ∀ v ∈ S, stabilizer_of_fixed_point P v) : ∃ x', FiniteDimAlgebraicClosure P O x' ∧ -(m : ℤ) ≤ O.to_fin_conversion x' := by
  obtain ⟨V, h1, h2⟩ := h.main_conclusion hm S hS hn
  obtain ⟨c₀, a₀, c₁, a₁, ne⟩ := Finset.one_lt_card.1 h1
  obtain ⟨v₀, b₀, e₀⟩ := h2 c₀ a₀
  obtain ⟨v₁, b₁, e₁⟩ := h2 c₁ a₁
  have d := sub_ne_zero.2 ne.symm
  obtain ⟨h3, h4⟩ := h.regular_add_scalar (inv_ne_zero d) (-((c₁ - c₀)⁻¹ * c₀))
  have ev : ∀ {v : surjective_valuation_structure (alg_closure K) P.Φ} {x : P.Φ} {c : alg_closure K} (α β : alg_closure K), v.valuation_bound_by_exp (x - algebraMap _ P.Φ c) 1 →
      v.valuation_bound_by_exp (α • x + algebraMap _ P.Φ β - algebraMap _ P.Φ (α * c + β)) 1 := fun α β e => by
    convert e.smul α using 1
    simp only [Algebra.smul_def, map_add, map_mul]
    ring
  have f₀ := ev (c₁ - c₀)⁻¹ (-((c₁ - c₀)⁻¹ * c₀)) e₀
  have f₁ := ev (c₁ - c₀)⁻¹ (-((c₁ - c₀)⁻¹ * c₀)) e₁
  rw [add_neg_cancel] at f₀
  rw [← sub_eq_add_neg (_ * c₁), ← mul_sub, inv_mul_cancel₀ d] at f₁
  refine ⟨_, ⟨h3, fun σ τ t => ?_⟩, h4.symm ▸ hm⟩
  generalize (c₁ - c₀)⁻¹ • x + algebraMap _ P.Φ (-((c₁ - c₀)⁻¹ * c₀)) = y at h3 f₀ f₁
  obtain ⟨α, β, e⟩ := h3.linear_map_preserves_reduction (a := τ y) (fun v ratio_le_sum_cross => h3.reg (t.prime_subgroup v) fun e => ratio_le_sum_cross (surjective_valuation_structure.eq_of_le_and_rev_le fun u hu => by
    obtain ⟨u, rfl⟩ := t.adjoin_surjectivity u
    rw [hO.upper_tail_sup t, ← e]
    exact hu)) (hO σ τ t y).ge
  have g₀ := ((hF _ b₀).upper_tail_sup t _ _).2 f₀
  have g₁ := ((hF _ b₁).upper_tail_sup t _ _).2 f₁
  rw [map_sub, t.1, e] at g₀ g₁
  have k₀ := valuation_root_uniqueness g₀ (ev α β f₀)
  have k₁ := valuation_root_uniqueness g₁ (ev α β f₁)
  rw [map_zero, mul_zero, zero_add] at k₀
  rw [map_one, mul_one, ← k₀, add_zero] at k₁
  rw [e, ← k₀, ← k₁, one_smul, map_zero, add_zero]

theorem FiniteDimAlgebraicClosure.val (h : FiniteDimAlgebraicClosure P O x) (d : is_eigenform_under_fixing_subgroup P) (ratio_le_sum_cross : stabilizer_of_fixed_point P v) {c : alg_closure K} (e : v.valuation_bound_by_exp (x - algebraMap _ P.Φ c) 1) :
    ∃ a, algebraMap K _ a = c := (InfiniteGalois.mem_range_algebraMap_iff_fixed c).2 fun σ => by
  obtain ⟨τ, t⟩ := d σ
  have h1 := (ratio_le_sum_cross.upper_tail_sup t _ _).2 e
  rw [map_sub, t.1, h.2 σ τ t] at h1
  exact valuation_root_uniqueness h1 e

variable {f : E291425.homogeneous_injective_system (alg_closure K) 2} (hf : ∀ i, ∃ F, f.F i = map (algebraMap K (alg_closure K)) F) (o : Over f P' P)
include hf
omit [CharZero K] in
theorem independent_family_Z {τ' : P'.Φ →+* P'.Φ} (t' : compatible_norm_map_structure P' σ τ') (t : compatible_norm_map_structure P σ τ) (u : P.Φ) : τ' (o.φ u) = o.φ (τ u) := by
  have h1 : ∀ i, τ' (f.primrec_fst_of_tuple P'.y i) = f.primrec_fst_of_tuple P'.y i := fun i => by
    obtain ⟨F, e⟩ := hf i
    rw [E291425.homogeneous_injective_system.primrec_fst_of_tuple, e]
    exact t'.aeval F
  have h2 := eq_inv_of_mul_eq_one_left ((o.eq P.b).symm.trans (by rw [P.one, map_one]))
  refine subfield_is_full (RingHom.eqLocusField (τ'.comp o.φ) ((o.φ : P.Φ →+* P'.Φ).comp τ)) (fun a => ?_) (fun j => ?_) u
  · change τ' (o.φ _) = o.φ (τ _)
    rw [t.1, o.φ.commutes, o.φ.commutes, t'.1]
  · change τ' (o.φ _) = o.φ (τ _)
    rw [t.2, o.eq, h2, map_mul, map_inv₀, h1, h1]
theorem stabilizer_of_fixed_point.project_x (d : is_eigenform_under_fixing_subgroup P') {w : surjective_valuation_structure (alg_closure K) P'.Φ} (h : stabilizer_of_fixed_point P' w) : stabilizer_of_fixed_point P (project_x o.φ w) := fun σ τ t u => by
  obtain ⟨τ', t'⟩ := d σ
  have h1 := h σ τ' t' (o.φ u)
  rw [independent_family_Z hf o t' t, valuation_pullback_formula, valuation_pullback_formula] at h1
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (valuation_scaling_factor_pos _ _).ne') h1

theorem teichmuller_product (d' : is_eigenform_under_fixing_subgroup P') (d : is_eigenform_under_fixing_subgroup P) {O : surjective_valuation_structure (alg_closure K) P'.Φ} {x : P'.Φ} {z : P.Φ} (h : FiniteDimAlgebraicClosure P' O x)
    (h' : FiniteDimAlgebraicClosure P (project_x o.φ O) z) (le : (project_x o.φ O).to_fin_conversion z ≤ O.to_fin_conversion x) : ∃ (m : ℕ) (ψ : homogeneous_injective_system K 1 m), 0 < m ∧ m ≤ rank_in_subset o.φ ∧
      (m = 1 → rank_in_subset o.φ = 1) ∧ aeval ![x, 1] (map (algebraMap K (alg_closure K)) (ψ.F 0)) =
        aeval ![x, 1] (map (algebraMap K (alg_closure K)) (ψ.F 1)) * o.φ z ∧ ∀ w (c c' : K), Val P' x w c → Val P z (project_x o.φ w) c' →
        ∃ a : K, a ≠ 0 ∧ a • ψ.H_det_one ![c, 1] = ![c', 1] := by
  obtain ⟨m, α, β, m0, m1, rho_inv_mul_eq_one, rel, extended_model, frobenius_composition⟩ := (hensel_derivative_val_one_factorization o.φ h.1 h'.1).2 le
  have fx : ∀ σ : alg_closure K ≃ₐ[K] alg_closure K, ∀ i < m, σ (α i) - α i = 0 ∧ σ (β i) - β i = 0 := fun σ => by
    obtain ⟨τ', t'⟩ := d' σ
    obtain ⟨τ, t⟩ := d σ
    have h1 := congrArg τ' rel
    simp only [Algebra.smul_def, map_add, map_sum, map_mul, map_pow, map_zero, t'.1, h.2 σ τ' t', independent_family_Z hf o t' t,
      h'.2 σ τ t] at h1 rel
    refine extended_model _ _ (Eq.trans ?_ (sub_eq_zero.2 (h1.trans rel.symm)))
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, map_sub, map_sub]; ring
  choose! a ha using fun i (hi : i ∈ Finset.range m) => (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (α i)).2
    fun σ => sub_eq_zero.1 (fx σ i (Finset.mem_range.1 hi)).1
  choose! b hb using fun i (hi : i ∈ Finset.range m) => (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) (β i)).2
    fun σ => sub_eq_zero.1 (fx σ i (Finset.mem_range.1 hi)).2
  obtain ⟨G, hG⟩ : ∃ G : (ℕ → K) → embedding_data_multivariate_system_framework K 1, ∀ a, G a = ∑ i ∈ Finset.range m, C (a i) * (X 0 ^ i * X 1 ^ (m - i)) :=
    ⟨_, fun _ => rfl⟩
  have g1 : ∀ a, (G a).IsHomogeneous m := fun a => by
    rw [hG]
    refine IsHomogeneous.sum _ _ _ fun i hi => IsHomogeneous.C_mul ?_ _
    simpa only [Nat.add_sub_cancel' (Finset.mem_range.1 hi).le] using
      (isHomogeneous_X_pow (R := K) (0 : Fin 2) i).mul (isHomogeneous_X_pow 1 (m - i))
  have g2 : ∀ {a : ℕ → K} {α : ℕ → alg_closure K}, (∀ i ∈ Finset.range m, algebraMap K _ (a i) = α i) → ∀ c : alg_closure K,
      aeval ![c, 1] (G a) = ∑ i ∈ Finset.range m, α i * c ^ i := fun e c => by
    rw [hG, map_sum]
    exact Finset.sum_congr rfl fun i hi => by simp [e i hi]
  have eta2_over_eta3_cubed : (-(X 0 ^ m + G b)).IsHomogeneous m := ((isHomogeneous_X_pow 0 m).add (g1 b)).neg
  have analytic_zeta_polynomial_dependence_result : ∀ c : alg_closure K, aeval ![c, 1] (-(X 0 ^ m + G b)) = -(c ^ m + ∑ i ∈ Finset.range m, β i * c ^ i) := fun c => by
    rw [map_neg, map_add, g2 hb]; simp
  refine ⟨m, ⟨![-(X 0 ^ m + G b), G a], Fin.forall_fin_two.2 ⟨eta2_over_eta3_cubed, g1 a⟩, fun y hy => ?_⟩, m0, m1, rho_inv_mul_eq_one, ?_,
    fun w c c' e e' => ?_⟩
  · have residual_vector : aeval y (-(X 0 ^ m + G b)) = 0 := hy 0
    have parameter_y_at_least_one : aeval y (G a) = 0 := hy 1
    have y2 : y 1 = 0 := by_contra fun n => by
      have e : (y 1)⁻¹ • y = ![(y 1)⁻¹ * y 0, 1] := funext (Fin.forall_fin_two.2 ⟨rfl, inv_mul_cancel₀ n⟩)
      refine frobenius_composition ((y 1)⁻¹ * y 0) (neg_eq_zero.1 ?_) ?_
      · rw [← analytic_zeta_polynomial_dependence_result, ← e, aeval_smul_homogeneous_valuation_ring_hom_properties_8 eta2_over_eta3_cubed, residual_vector, mul_zero]
      · rw [← g2 ha, ← e, aeval_smul_homogeneous_valuation_ring_hom_properties_8 (g1 a), parameter_y_at_least_one, mul_zero]
    rw [hG, map_neg, map_add, map_sum, Finset.sum_eq_zero fun i hi => by
      simp [y2, Nat.sub_ne_zero_of_lt (Finset.mem_range.1 hi)]] at residual_vector
    exact funext (Fin.forall_fin_two.2 ⟨by simpa [m0.ne'] using residual_vector, y2⟩)
  · have integer_null_vector_existence_result : ∀ {a : ℕ → K} {α : ℕ → alg_closure K}, (∀ i ∈ Finset.range m, algebraMap K _ (a i) = α i) →
        aeval ![x, 1] (map (algebraMap K (alg_closure K)) (G a)) = ∑ i ∈ Finset.range m, algebraMap _ _ (α i) * x ^ i := fun e => by
      rw [hG, map_sum, map_sum]
      exact Finset.sum_congr rfl fun i hi => by simp [e i hi]
    change aeval _ (map _ (-(X 0 ^ m + G b))) = aeval _ (map _ (G a)) * _
    rw [map_neg, map_neg, map_add, map_add, integer_null_vector_existence_result ha, integer_null_vector_existence_result hb, neg_eq_iff_add_eq_zero, Finset.sum_mul, add_assoc,
      ← Finset.sum_add_distrib]
    exact Eq.trans (congrArg₂ _ (by simp) (Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def]; ring)) rel
  have var_index_eq : ∀ A : embedding_data_multivariate_system_framework K 1, algebraMap K (alg_closure K) (eval ![c, 1] A) = aeval ![algebraMap K (alg_closure K) c, 1] A := fun A =>
    (algHom_commutes_aeval_derivation_conductor_valuation (Algebra.ofId K (alg_closure K)) _ A).trans
      (congrArg (aeval · A) (funext (Fin.forall_fin_two.2 ⟨rfl, map_one _⟩)))
  have nat_index_eq := (valuation_unit_equiv o.φ w _).2 e'
  rw [map_sub, o.φ.commutes] at nat_index_eq
  have pair_two_eq_add := surjective_valuation_structure.val_aeval_approx (v := w) (y := ![x, o.φ z]) (x := ![algebraMap K _ c, algebraMap K _ c'])
    (Fin.forall_fin_two.2 ⟨e, nat_index_eq⟩) (X 0 ^ m + ∑ i ∈ Finset.range m, (C (α i) * X 1 + C (β i)) * X 0 ^ i)
  rw [show aeval ![x, o.φ z] (X 0 ^ m + ∑ i ∈ Finset.range m, (C (α i) * X 1 + C (β i)) * X 0 ^ i) = 0 by
    simpa [Algebra.smul_def] using rel, zero_sub, ← map_neg, w.algebraMap_val_ge_one_iff_eq_zero, neg_eq_zero] at pair_two_eq_add
  have pair_three_eq_mul : eval ![c, 1] (-(X 0 ^ m + G b)) = eval ![c, 1] (G a) * c' := (algebraMap K (alg_closure K)).injective (by
    rw [map_mul, var_index_eq, var_index_eq, analytic_zeta_polynomial_dependence_result, g2 ha, neg_eq_iff_add_eq_zero, ← pair_two_eq_add, Finset.sum_mul, add_assoc, ← Finset.sum_add_distrib,
      map_add, map_sum]
    exact congrArg₂ _ (by simp) (Finset.sum_congr rfl fun i _ => by simp; ring))
  have pair_four_eq_neg : eval ![c, 1] (G a) ≠ 0 := fun n => frobenius_composition (algebraMap K _ c)
    (neg_eq_zero.1 (by rw [← analytic_zeta_polynomial_dependence_result, ← var_index_eq, pair_three_eq_mul, n, zero_mul, map_zero])) (by rw [← g2 ha, ← var_index_eq, n, map_zero])
  exact ⟨_, inv_ne_zero pair_four_eq_neg, funext (Fin.forall_fin_two.2
    ⟨(congrArg (_ * ·) pair_three_eq_mul).trans (inv_mul_cancel_left₀ pair_four_eq_neg c'), inv_mul_cancel₀ pair_four_eq_neg⟩)⟩

end
end height_chain_conjectures.C
