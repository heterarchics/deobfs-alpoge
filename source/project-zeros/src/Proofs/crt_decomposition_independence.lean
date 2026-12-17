module
public import Proofs.modified_measure_construction
public import Proofs.convex_sum_pairing_bounds
public import Proofs.independent_bilinear_bounds
public import Proofs.uniform_independence_norm
public import Proofs.cone_lower_bounds
public import Proofs.family_independence_lemmas
public import Proofs.weak_dependence_telescoping
public import Proofs.zmod_lift_independence
public import Proofs.pairwise_independence_sum
public import Proofs.finset_sum_pairing_identities
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.uniform_random_var_equiv

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.crt_decomposition_independence_2

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation

theorem prime_times_coprime_quotient {σ : Type} [DecidableEq σ] {m : ℕ} {Q : Fin m → Nat.Primes}
    (hQ : Function.Injective Q) (A : Fin m → Finset σ) {j : Fin m} {α : σ} (hα : α ∈ A j) :
    (Q j : ℕ) * (product_primes_containing Q A α / Q j) = product_primes_containing Q A α ∧
      Nat.Coprime (Q j) (product_primes_containing Q A α / Q j) := by
  classical
  have hj : j ∈ Finset.univ.filter (fun i => α ∈ A i) := by simp [hα]
  have hsplit : product_primes_containing Q A α = (Q j : ℕ) * ∏ i ∈ (Finset.univ.filter (fun i => α ∈ A i)).erase j, (Q i : ℕ) := by
    unfold product_primes_containing
    exact (Finset.mul_prod_erase _ (fun i => (Q i : ℕ)) hj).symm
  have hpos : 0 < (Q j : ℕ) := (Q j).2.pos
  have log_height_division_bound : product_primes_containing Q A α / Q j = ∏ i ∈ (Finset.univ.filter (fun i => α ∈ A i)).erase j, (Q i : ℕ) := by
    rw [hsplit, Nat.mul_div_cancel_left _ hpos]
  refine ⟨by rw [log_height_division_bound, ← hsplit], ?_⟩
  rw [log_height_division_bound]
  refine Nat.Coprime.prod_right fun i hi => ?_
  have hij : i ≠ j := Finset.ne_of_mem_erase hi
  exact (Nat.coprime_primes (Q j).2 (Q i).2).2 fun h => hij (hQ (Subtype.ext h.symm))

def chinese_remainder_decomp (q n P D Ω : ℕ) [NeZero q] [NeZero n] (sym_implies : 0 < Ω) (hq : Ω ∣ q) :
    ZMod q × ZMod n → (ZMod P × Fin (q / Ω)) × (Fin Ω × ZMod D) := fun p =>
  (((((p.1.val + p.2.val : ℕ)) : ZMod P), ⟨p.1.val / Ω, Nat.div_lt_div_of_lt_of_dvd hq (ZMod.val_lt p.1)⟩),
    (⟨p.1.val % Ω, Nat.mod_lt _ sym_implies⟩, ((p.1.val + p.2.val : ℕ) : ZMod D)))

theorem chinese_remainder_decomp_injective (q n P D Ω : ℕ) [NeZero q] [NeZero n] (sym_implies : 0 < Ω) (hq : Ω ∣ q)
    (h_product_bound_6 : P * D = n) (hcop : Nat.Coprime P D) : Function.Injective (chinese_remainder_decomp q n P D Ω sym_implies hq) := by
  rintro ⟨x, e⟩ ⟨x', e'⟩ h
  simp only [chinese_remainder_decomp, Prod.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have hx : x.val = x'.val := by rw [← Nat.div_add_mod x.val Ω, ← Nat.div_add_mod x'.val Ω, h2, h3]
  have hxx : x = x' := ZMod.val_injective q hx
  subst hxx
  rw [ZMod.natCast_eq_natCast_iff] at h1 h4
  have hm : x.val + e.val ≡ x.val + e'.val [MOD n] := by
    have := (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨h1, h4⟩
    rwa [h_product_bound_6] at this
  have he : e.val ≡ e'.val [MOD n] := Nat.ModEq.add_left_cancel' _ hm
  have coroot_commutes_with_other_e : e.val = e'.val := by
    unfold Nat.ModEq at he
    rwa [Nat.mod_eq_of_lt (ZMod.val_lt e), Nat.mod_eq_of_lt (ZMod.val_lt e')] at he
  exact Prod.ext rfl (ZMod.val_injective n coroot_commutes_with_other_e)

theorem chinese_remainder_decomp_bijective (q n P D Ω : ℕ) [NeZero q] [NeZero n] [NeZero P] [NeZero D] (sym_implies : 0 < Ω)
    (hq : Ω ∣ q) (h_product_bound_6 : P * D = n) (hcop : Nat.Coprime P D) : Function.Bijective (chinese_remainder_decomp q n P D Ω sym_implies hq) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨chinese_remainder_decomp_injective q n P D Ω sym_implies hq h_product_bound_6 hcop, ?_⟩
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin]
  obtain ⟨r, rfl⟩ := hq
  rw [Nat.mul_div_cancel_left _ sym_implies, ← h_product_bound_6]
  ring

theorem indep_of_pointwise_indep {ι : Type} [Fintype ι] {Γ Δ : ι → Type} {U : ∀ k, product_finite_type → Γ k}
    {R : ∀ k, product_finite_type → Δ k} (hW : mutually_independent fun k => shifted_pair (U k) (R k)) (hU : mutually_independent U) (hR : mutually_independent R)
    (h : ∀ k, Indep (U k) (R k)) : Indep (fun ω k => U k ω) (fun ω k => R k ω) := by
  refine ⟨locality_of_product_family hU.1, locality_of_product_family hR.1, fun c z => ?_⟩
  have e1 : (fun ω => (fun k => U k ω) = c ∧ (fun k => R k ω) = z) =
      fun ω => ∀ k, shifted_pair (U k) (R k) ω = (c k, z k) := by
    funext ω; apply propext; simp only [funext_iff, shifted_pair, Prod.mk.injEq, forall_and]
  have e2 : (fun ω => (fun k => U k ω) = c) = fun ω => ∀ k, U k ω = c k := by
    funext ω; exact propext funext_iff
  have eval_rename_sum_inr_eq_aeval_map : (fun ω => (fun k => R k ω) = z) = fun ω => ∀ k, R k ω = z k := by
    funext ω; exact propext funext_iff
  rw [e1, e2, eval_rename_sum_inr_eq_aeval_map, hW.2 (fun k => (c k, z k)), hU.2 c, hR.2 z, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  have bounded_rational_projection_from_linear_map : (fun ω => shifted_pair (U k) (R k) ω = (c k, z k)) = fun ω => U k ω = c k ∧ R k ω = z k := by
    funext ω; exact propext Prod.ext_iff
  rw [bounded_rational_projection_from_linear_map]
  exact (h k).2.2 (c k) (z k)

theorem witt_vector_coefficient_identity_witt_vector_teichmuller_eval {κ : Type} [Fintype κ] [DecidableEq κ] {q n q' : κ → ℕ} [∀ k, NeZero (q k)]
    [∀ k, NeZero (n k)] [∀ k, NeZero (q' k)] {X₁ : ∀ k, product_finite_type → ZMod (q k)} {E : ∀ k, product_finite_type → ZMod (n k)}
    {X' : ∀ k, product_finite_type → ZMod (q' k)} (hU : uniform_random_variable fun ω k => (X₁ k ω, E k ω, X' k ω)) :
    mutually_independent (fun k => shifted_pair (X₁ k) (shifted_pair (E k) (X' k))) ∧ (∀ k, uniform_random_variable (shifted_pair (X₁ k) (shifted_pair (E k) (X' k)))) ∧
      ∀ k, uniform_random_variable (shifted_pair (X₁ k) (E k)) := by
  have h := (indep_pi_iff (E := fun k => shifted_pair (X₁ k) (shifted_pair (E k) (X' k)))).1 hU
  refine ⟨h.2, h.1, fun k => ?_⟩
  obtain ⟨h1, h2, h3⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 (h.1 k)
  obtain ⟨h4, -, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h2
  exact indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h1, h4, h3.mono (independent_family_measure.indep_self _) fun ω ω' e => by
    simp only [shifted_pair, Prod.mk.injEq] at e; exact e.1⟩

theorem indep_after_crt_decomposition {q n : ℕ} [NeZero q] [NeZero n] {x : product_finite_type → ZMod q} {e : product_finite_type → ZMod n}
    (hxe : uniform_random_variable (shifted_pair x e)) (P D Ω : ℕ) [NeZero P] [NeZero D] (sym_implies : 0 < Ω) (hq : Ω ∣ q) (h_product_bound_6 : P * D = n)
    (hcop : Nat.Coprime P D) :
    Indep (fun ω => ((((x ω).val + (e ω).val : ℕ) : ZMod P), (x ω).val / Ω))
        (fun ω => ((x ω).val % Ω, ((x ω).val + (e ω).val) % D)) ∧
      measurable_wrt (shifted_pair x e) (shifted_pair (fun ω => ((((x ω).val + (e ω).val : ℕ) : ZMod P), (x ω).val / Ω))
        (fun ω => ((x ω).val % Ω, ((x ω).val + (e ω).val) % D))) := by
  have hb := chinese_remainder_decomp_bijective q n P D Ω sym_implies hq h_product_bound_6 hcop
  have hI := independence_of_split_components hxe (Equiv.ofBijective _ hb)
  refine ⟨hI.mono (fun ω ω' h => ?_) (fun ω ω' h => ?_), fun ω ω' h => ?_⟩
  · simp only [Equiv.ofBijective_apply, chinese_remainder_decomp, shifted_pair, Prod.mk.injEq, Fin.mk.injEq] at h ⊢
    exact h
  · simp only [Equiv.ofBijective_apply, chinese_remainder_decomp, shifted_pair, Prod.mk.injEq, Fin.mk.injEq] at h ⊢
    refine ⟨h.1, ?_⟩
    rw [← ZMod.natCast_eq_natCast_iff']
    exact h.2
  · apply chinese_remainder_decomp_injective q n P D Ω sym_implies hq h_product_bound_6 hcop
    simp only [shifted_pair, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    simp only [chinese_remainder_decomp, Prod.mk.injEq, Fin.mk.injEq]
    refine ⟨⟨h1, h2⟩, h3, ?_⟩
    rw [ZMod.natCast_eq_natCast_iff']
    exact h4

theorem filter_sum_eq_if_sum {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {𝒦 : Set X} (h : convex_hull_like_set 𝒦)
    {κ : Type} [Fintype κ] (p : κ → Prop) [DecidablePred p] {u : κ → X} (hu : ∀ k, p k → u k ∈ 𝒦) :
    span_of_finset_pairwise (Finset.univ.filter p) u = span_of_finset_pairwise Finset.univ fun k => if p k then u k else 0 := by
  refine convex_hull_like_set.sum_equality_from_pairing h (fun i hi => hu i (Finset.mem_filter.1 hi).2) (fun i _ => ?_) fun z _ => ?_
  · split_ifs with hp
    · exact hu i hp
    · exact h.zero
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp [inner_zero_right_normed_cone_structure_3]

theorem bilinear_form_shift_inequality {A : matroid_structure_entropy_decomposition_determinant_3} (hI : isometry_on_units A) (ℓ : Nat.Primes) {Γ Δ : Type} {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ}
    (one_point_weighted_sum_probabilistic_independence_bounds : Indep Z Z') {x : A.M.F} (hx : stabilizer_of_coloring Z' x) (hx0 : x.step_mean = 0) {y : A.M.F} (hy : y.step_mean = 0) (c : ℝ≥0) :
    (A.pl ℓ).b y ((A.pl ℓ).base_point x) + c * inner_product_form y (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant Z) ≤
      (A.pl ℓ).b y ((A.pl ℓ).base_point (x ⊞₂ c • kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant Z)) := by
  by_cases hc : c = 0
  · subst hc
    simp [op_zero_right]
  · have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
    have hp : ((path_x.F (Setoid.ker Z)).scaling (c : ℝ)).is_admissible_path_admissible_path_inner_product := (kernel_quotient_valid one_point_weighted_sum_probabilistic_independence_bounds.1).imp fun _ h => h.scaling hc'
    have hF : A.F ((path_x.F (Setoid.ker Z)).scaling (c : ℝ)) = c • kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant Z :=
      A.toadmissible_structure_entropy_decomposition_determinant.scale c _ hc (kernel_quotient_valid one_point_weighted_sum_probabilistic_independence_bounds.1)
    have hu : stabilizer_of_coloring Z (A.F ((path_x.F (Setoid.ker Z)).scaling (c : ℝ))) := by
      rw [hF]; exact (fixed_set_of_cocycle_nonempty_closed Z).1.smul c _ (W_Z_satisfies_predicate one_point_weighted_sum_probabilistic_independence_bounds.1)
    have h := indep_bilinear_inequality hI ℓ one_point_weighted_sum_probabilistic_independence_bounds hp hu hx hx0 hy
    rwa [hF, inner_smul_right_normed_cone_structure] at h

theorem scalar_mul_sum_commute_2 {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {ι : Type} [Fintype ι] {Γ : ι → Type}
    {V : ∀ k, product_finite_type → Γ k} (hV : mutually_independent V) (hL : ∀ k, Loc (V k)) (c : ℝ≥0) :
    span_of_finset_pairwise Finset.univ (fun k => c • kernel_quotient_path_construction W (V k)) = c • kernel_quotient_path_construction W (fun ω k => V k ω) := by
  rw [← scale_one_gives_second W hV hL, additive_combinatorics_sieve.matrix_patch, additive_combinatorics_sieve.scalar_mul_sum_commutes]
  simp only [Pi.one_apply, one_smul]

theorem product_bound_by_ratio {T β e z S t M : ℝ} (hT : 100 ≤ T) (hS : 100 ≤ S) (h_witness_3 : z ≤ S) (hST : S ≤ T)
    (he0 : 0 ≤ e) (he : e * T ^ 6 ≤ 1) (hβ : 0 ≤ β) (ht : t ≤ 2 * z * β) (hM : 0 ≤ M) :
    t * (M * (100 * e * T)) ≤ M * β / (2 * S ^ 2) := by
  have hS0 : 0 < S := by linarith
  have hA : 0 ≤ M * (100 * e * T) := by positivity
  have h1 : t * (M * (100 * e * T)) ≤ (2 * S * β) * (M * (100 * e * T)) :=
    mul_le_mul_of_nonneg_right (ht.trans (by nlinarith)) hA
  have det_diophantine : S ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ hS0.le hST 3
  have iterated_tower_bounds_2 : 400 ≤ T ^ 2 := by nlinarith
  have h2 : 400 * S ^ 3 * e * T ≤ 1 := by
    have h3 : 400 * S ^ 3 * T ≤ T ^ 6 := by
      have : 400 * S ^ 3 * T ≤ T ^ 2 * T ^ 3 * T := by
        have valuation_subring_integral : 0 ≤ T := by linarith
        have : 400 * S ^ 3 ≤ T ^ 2 * T ^ 3 := mul_le_mul iterated_tower_bounds_2 det_diophantine (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right this valuation_subring_integral
      calc 400 * S ^ 3 * T ≤ T ^ 2 * T ^ 3 * T := this
        _ = T ^ 6 := by ring
    calc 400 * S ^ 3 * e * T = e * (400 * S ^ 3 * T) := by ring
      _ ≤ e * T ^ 6 := mul_le_mul_of_nonneg_left h3 he0
      _ ≤ 1 := he
  rw [le_div_iff₀ (by positivity)]
  calc t * (M * (100 * e * T)) * (2 * S ^ 2) ≤ (2 * S * β) * (M * (100 * e * T)) * (2 * S ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (400 * S ^ 3 * e * T) * (M * β) := by ring
    _ ≤ 1 * (M * β) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = M * β := one_mul _

end spectral_character_approximation.crt_decomposition_independence_2
