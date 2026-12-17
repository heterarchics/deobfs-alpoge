import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace pi_adic_spanning_module

open IsLocalRing Module

lemma scalar_torsion_free {O : Type} (F : Type) {E : Type} [CommRing O] [Field F] [Algebra O F]
    [IsFractionRing O F] [AddCommGroup E] [Module F E] [Module O E] [IsScalarTower O F E]
    {a : O} (ha : a ≠ 0) {e : E} (h : a • e = 0) : e = 0 := by
  rw [← algebraMap_smul F a e] at h
  exact (smul_eq_zero.mp h).resolve_left
    ((map_ne_zero_iff _ (IsFractionRing.injective O F)).mpr ha)

section

variable {O F E : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field F]
  [Algebra O F] [IsFractionRing O F] [AddCommGroup E] [Module F E] [Module O E]
  [IsScalarTower O F E]

lemma congruence_iff_irreducible_power_divides {π : O} (hπ : Irreducible π) {n : ℕ} {x y : O} :
    x ≡ y [SMOD (maximalIdeal O ^ n • ⊤ : Submodule O O)] ↔ π ^ n ∣ x - y := by
  rw [SModEq.sub_mem, (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ,
    Ideal.span_singleton_pow, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.mem_span_singleton]

def def_reduces_mod_maximal_ideal (π : O) (N : Submodule O E) {r : ℕ} (v : Fin r → E) : Prop :=
  ∀ a : Fin r → O, (∃ w ∈ N, ∑ i, a i • v i = π • w) → ∀ i, a i ∈ maximalIdeal O

lemma irreducible_pi_spanning_implies_linear_independent [IsAdicComplete (maximalIdeal O) O] {π : O}
    (hπ : Irreducible π) {N : Submodule O E} {r : ℕ} {v : Fin r → E} (frame_derivative_formula : def_reduces_mod_maximal_ideal π N v) :
    LinearIndependent F v := by
  have hm := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ
  have key : ∀ n : ℕ, ∀ a : Fin r → O, ∑ i, a i • v i = 0 → ∀ i, a i ∈ maximalIdeal O ^ n := by
    intro n
    induction n with
    | zero => intro a _ i; simp
    | succ n ih =>
      intro a ha i
      have hmem : ∀ j, a j ∈ maximalIdeal O := frame_derivative_formula a ⟨0, N.zero_mem, by rw [ha, smul_zero]⟩
      have hb : ∀ j, ∃ b, a j = π * b := fun j => by
        have h := hmem j
        rw [hm, Ideal.mem_span_singleton] at h
        exact h
      choose b hb using hb
      have hsum : π • ∑ j, b j • v j = 0 := by
        rw [Finset.smul_sum]
        simp_rw [smul_smul, ← hb]
        exact ha
      have h := ih b (scalar_torsion_free F hπ.ne_zero hsum) i
      rw [hb i, pow_succ']
      exact Ideal.mul_mem_mul (by rw [hm]; exact Ideal.mem_span_singleton_self π) h
  rw [← LinearIndependent.iff_fractionRing O F, Fintype.linearIndependent_iff]
  intro a ha i
  refine IsHausdorff.haus' (I := maximalIdeal O) (a i) fun n => ?_
  rw [congruence_iff_irreducible_power_divides hπ, sub_zero, ← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow, ← hm]
  exact key n a ha i

lemma maximal_pi_spanning_decomposition {π : O} (hπ : Irreducible π) {N : Submodule O E} {r : ℕ}
    {v : Fin r → E} (frame_derivative_formula : def_reduces_mod_maximal_ideal π N v)
    (hmax : ∀ x ∈ N, ¬ def_reduces_mod_maximal_ideal π N (Fin.snoc v x : Fin (r + 1) → E)) :
    ∀ x ∈ N, ∃ a : Fin r → O, ∃ w ∈ N, x = ∑ i, a i • v i + π • w := by
  have hm := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ
  intro x hx
  by_contra hno
  apply hmax x hx
  rintro a ⟨w, hw, hsum⟩
  rw [Fin.sum_univ_castSucc] at hsum
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hsum
  have hlast : a (Fin.last r) ∈ maximalIdeal O := by
    by_contra hu
    obtain ⟨u, hu⟩ := IsLocalRing.notMem_maximalIdeal.mp hu
    apply hno
    refine ⟨fun i => -(↑u⁻¹ * a (Fin.castSucc i)), (↑u⁻¹ : O) • w, N.smul_mem _ hw, ?_⟩
    have hx' : x = (↑u⁻¹ : O) • (π • w - ∑ i, a (Fin.castSucc i) • v i) := by
      rw [← hsum, add_sub_cancel_left, ← hu, smul_smul, Units.inv_mul, one_smul]
    rw [hx', smul_sub, smul_comm _ π w, Finset.smul_sum]
    simp only [smul_smul, neg_smul, Finset.sum_neg_distrib]
    abel
  have hdvd : π ∣ a (Fin.last r) := by
    rw [hm, Ideal.mem_span_singleton] at hlast
    exact hlast
  obtain ⟨c, hc⟩ := hdvd
  have h_prod_bound := frame_derivative_formula (fun i => a (Fin.castSucc i)) ⟨w - c • x, N.sub_mem hw (N.smul_mem c hx), by
    rw [smul_sub, smul_smul, ← hc, ← hsum]
    abel⟩
  intro i
  exact Fin.lastCases (motive := fun i => a i ∈ maximalIdeal O) hlast (fun j => h_prod_bound j) i

lemma pi_adic_approximation [IsAdicComplete (maximalIdeal O) O] {π : O} (hπ : Irreducible π)
    {N : Submodule O E} {r : ℕ} {v : Fin r → E} (h_weight_cond_2 : ∀ i, v i ∈ N)
    (hcov : ∀ x ∈ N, ∃ a : Fin r → O, ∃ w ∈ N, x = ∑ i, a i • v i + π • w)
    (x : E) (hx : x ∈ N) :
    ∃ L : Fin r → O, ∀ n : ℕ, ∃ w ∈ N, x - ∑ i, L i • v i = π ^ n • w := by
  choose A W hW h_w_bound_2 using fun z : N => hcov z.1 z.2
  let root_in_subfield : ℕ → N := fun k => Nat.rec ⟨x, hx⟩ (fun _ z => ⟨W z, hW z⟩) k
  have hzs : ∀ k, (root_in_subfield (k + 1)).1 = W (root_in_subfield k) := fun _ => rfl
  let c : ℕ → Fin r → O := fun k i => ∑ j ∈ Finset.range k, π ^ j * A (root_in_subfield j) i
  have hc : ∀ k i, c (k + 1) i = c k i + π ^ k * A (root_in_subfield k) i :=
    fun k i => Finset.sum_range_succ _ _
  have hxk : ∀ k, x = ∑ i, c k i • v i + π ^ k • (root_in_subfield k).1 := by
    intro k
    induction k with
    | zero => simp [c, root_in_subfield]
    | succ k ih =>
      rw [hzs]
      conv_lhs => rw [ih, h_w_bound_2 (root_in_subfield k)]
      simp only [hc, add_smul, Finset.sum_add_distrib, smul_add, Finset.smul_sum, smul_smul,
        pow_succ]
      abel
  have h_deriv_bound_10 : ∀ i {m n : ℕ}, m ≤ n → π ^ m ∣ c n i - c m i := by
    intro i m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      rw [hc, add_sub_right_comm]
      exact dvd_add ih (dvd_mul_of_dvd_left (pow_dvd_pow π hmn) _)
  have hlim : ∀ i, ∃ L : O, ∀ n, π ^ n ∣ c n i - L := by
    intro i
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (IsAdicComplete.toIsPrecomplete (I := maximalIdeal O))
      (f := fun k => c k i) (fun {m n} hmn => (congruence_iff_irreducible_power_divides hπ).mpr (by
        rw [← neg_sub]; exact (dvd_neg).mpr (h_deriv_bound_10 i hmn)))
    exact ⟨L, fun n => (congruence_iff_irreducible_power_divides hπ).mp (hL n)⟩
  choose L hL using hlim
  refine ⟨L, fun n => ?_⟩
  choose d hd using fun i => hL i n
  refine ⟨∑ i, d i • v i + (root_in_subfield n).1, N.add_mem (N.sum_mem fun i _ => N.smul_mem _ (h_weight_cond_2 i)) (root_in_subfield n).2, ?_⟩
  conv_lhs => rw [hxk n]
  rw [smul_add, Finset.smul_sum]
  simp only [smul_smul, ← hd, sub_smul, Finset.sum_sub_distrib]
  abel

lemma pi_power_divisibility_closure {π : O} (hπ : Irreducible π) {N : Submodule O E} {y : E}
    (hy : ∀ n : ℕ, ∃ w ∈ N, y = π ^ n • w) (t : F) : t • y ∈ N := by
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors O) t
  dsimp only at hab
  have corollary_Q : (b : O) ≠ 0 := nonZeroDivisors.ne_zero b.2
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible corollary_Q hπ
  obtain ⟨w, hw, rfl⟩ := hy n
  have hunit : algebraMap O F ↑u * algebraMap O F ↑u⁻¹ = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have ht : t * algebraMap O F (π ^ n) = algebraMap O F (a * ↑u⁻¹) := by
    rw [map_mul, ← hab, hu, map_mul]
    linear_combination (-(t * algebraMap O F (π ^ n))) * hunit
  rw [← algebraMap_smul F (π ^ n) w, smul_smul, ht, algebraMap_smul]
  exact N.smul_mem _ hw

end

end pi_adic_spanning_module

theorem pi_adic_spanning_module : bounded_height_number_field_structure := by
  unfold bounded_height_number_field_structure dvr_predicate_wrapper
  intro O F _ _ _ _ _ _ hcomp E _ _ _ _ _ N has_deriv_at_smul_single
  have := hcomp
  classical
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  let P : ℕ → Prop := fun r => ∃ v : Fin r → E, (∀ i, v i ∈ N) ∧ pi_adic_spanning_module.def_reduces_mod_maximal_ideal π N v
  have hP0 : P 0 := ⟨Fin.elim0, fun i => i.elim0, fun _ _ i => i.elim0⟩
  have h_subset_span : ∀ r, P r → r ≤ Module.finrank F E := fun r ⟨_, _, frame_derivative_formula⟩ => by
    simpa using (pi_adic_spanning_module.irreducible_pi_spanning_implies_linear_independent (F := F) hπ frame_derivative_formula).fintype_card_le_finrank
  obtain ⟨v, h_weight_cond_2, frame_derivative_formula⟩ : P (Nat.findGreatest P (Module.finrank F E)) :=
    Nat.findGreatest_spec (Nat.zero_le _) hP0
  have hmax : ∀ x ∈ N, ¬ pi_adic_spanning_module.def_reduces_mod_maximal_ideal π N
      (Fin.snoc v x : Fin (Nat.findGreatest P (Module.finrank F E) + 1) → E) := by
    intro x hx h
    have hP : P (Nat.findGreatest P (Module.finrank F E) + 1) :=
      ⟨Fin.snoc v x, fun i => Fin.lastCases (motive := fun i => (Fin.snoc v x : _ → E) i ∈ N)
        (by simpa using hx) (fun j => by simpa using h_weight_cond_2 j) i, h⟩
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (h_subset_span _ hP) hP
  have hcov := pi_adic_spanning_module.maximal_pi_spanning_decomposition hπ frame_derivative_formula hmax
  refine ⟨Finset.univ.image v, ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact h_weight_cond_2 i
  · intro x hx
    obtain ⟨L, hL⟩ := pi_adic_spanning_module.pi_adic_approximation hπ h_weight_cond_2 hcov x hx
    have h0 := has_deriv_at_smul_single _ (pi_adic_spanning_module.pi_power_divisibility_closure hπ hL)
    rw [sub_eq_zero] at h0
    rw [h0]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end bounded_height_framework.smooth_proper_integral_curve
