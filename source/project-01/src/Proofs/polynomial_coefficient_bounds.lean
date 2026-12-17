module
public import Proofs.derivative_height_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.four_distinct_indices.polynomial_coefficient_bounds_4
open MvPolynomial bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.height_bound_system System

theorem nat_abs_coeff_sum_le_add {ι : Type} (P Q : MvPolynomial ι ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  have hP : ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs =
      ∑ a ∈ P.support, (P.coeff a).natAbs :=
    (Finset.sum_subset Finset.subset_union_left fun a _ ha => by
      rw [notMem_support_iff.mp ha, Int.natAbs_zero]).symm
  have hQ : ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs =
      ∑ a ∈ Q.support, (Q.coeff a).natAbs :=
    (Finset.sum_subset Finset.subset_union_right fun a _ ha => by
      rw [notMem_support_iff.mp ha, Int.natAbs_zero]).symm
  calc ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs
      ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)
    _ = _ := by rw [Finset.sum_add_distrib, hP, hQ]

theorem nat_abs_coeff_sum_le_finset_sum {ι κ : Type} (s : Finset κ)
    (P : κ → MvPolynomial ι ℤ) :
    ∑ a ∈ (∑ k ∈ s, P k).support, ((∑ k ∈ s, P k).coeff a).natAbs ≤
      ∑ k ∈ s, ∑ a ∈ (P k).support, ((P k).coeff a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact (nat_abs_coeff_sum_le_add _ _).trans (Nat.add_le_add_left ih _)

theorem monomial_coeff_nat_abs_sum {ι : Type} (s : ι →₀ ℕ) (c : ℤ) :
    ∑ a ∈ (monomial s c).support, ((monomial s c).coeff a).natAbs = c.natAbs := by
  classical
  rw [support_monomial]
  split_ifs with h <;> simp [h]

theorem monomial_algebraic_independence_bounding_3 {ι : Type} {g : ℕ} (s : ι →₀ ℕ) (c : ℤ)
    (hs : (s.sum fun _ e => e) ≤ g) (hc : c.natAbs ≤ 2 ^ g) : bounded_height_number_field_conditions g (monomial s c) :=
  ⟨(totalDegree_monomial_le s c).trans hs, by rwa [monomial_coeff_nat_abs_sum]⟩

theorem sum_of_monomials_bounded {ι : Type} {g : ℕ} (s t : ι →₀ ℕ) (c d : ℤ)
    (hs : (s.sum fun _ e => e) ≤ g) (ht : (t.sum fun _ e => e) ≤ g)
    (hcd : c.natAbs + d.natAbs ≤ 2 ^ g) : bounded_height_number_field_conditions g (monomial s c + monomial t d) := by
  refine ⟨(totalDegree_add _ _).trans (max_le ?_ ?_), ?_⟩
  · exact (totalDegree_monomial_le s c).trans hs
  · exact (totalDegree_monomial_le t d).trans ht
  · refine (nat_abs_coeff_sum_le_add _ _).trans ?_
    rwa [monomial_coeff_nat_abs_sum, monomial_coeff_nat_abs_sum]

theorem injective_rename_preserves_coeff_nat_abs_sum {ι τ : Type} {f : ι → τ} (hf : Function.Injective f)
    (P : MvPolynomial ι ℤ) :
    ∑ b ∈ (rename f P).support, ((rename f P).coeff b).natAbs =
      ∑ b ∈ P.support, (P.coeff b).natAbs := by
  classical
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

theorem height_rename_height_degree_bounds_2 {ι τ : Type} {g : ℕ} {f : ι → τ} (hf : Function.Injective f)
    {P : MvPolynomial ι ℤ} (hP : bounded_height_number_field_conditions g P) : bounded_height_number_field_conditions g (rename f P) :=
  ⟨(totalDegree_rename_le _ _).trans hP.1, (injective_rename_preserves_coeff_nat_abs_sum hf P).le.trans hP.2⟩

theorem poly_degree_monotone_algebraic_independence_bounding {ι : Type} {g g' : ℕ} {P : MvPolynomial ι ℤ} (hP : bounded_height_number_field_conditions g P)
    (hg : g ≤ g') : bounded_height_number_field_conditions g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem linear_binomial_bounded {ι : Type} {g : ℕ} (hg : 2 ≤ g) (a b : ι) {c : ℕ}
    (hc : c ≤ 2) : bounded_height_number_field_conditions g (X a + C (c : ℤ) * X b) := by
  have h : 2 ^ 2 ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
  rw [C_mul_X_eq_monomial]
  exact sum_of_monomials_bounded _ _ _ _ (by simp; omega) (by simp; omega) (by simp; omega)

theorem variable_minus_one_bounded_polynomial_coefficient_bounds_3 {ι : Type} {g : ℕ} (hg : 1 ≤ g) (a : ι) :
    bounded_height_number_field_conditions g (X a - 1 : MvPolynomial ι ℤ) := by
  have h : 2 ^ 1 ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
  rw [sub_eq_add_neg, ← C_1, ← C_neg, C_apply]
  exact sum_of_monomials_bounded _ _ _ _ (by simp; omega) (by simp) (by simp; omega)

theorem coeff_bound_variable_coefficient_bound_shift {ι : Type} {g : ℕ} (hg : 1 ≤ g) (a : ι) :
    bounded_height_number_field_conditions g (X a : MvPolynomial ι ℤ) :=
  monomial_algebraic_independence_bounding_3 _ _ (by simp; omega) (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)

theorem height_C_polynomial_l1_norm_height {ι : Type} {g : ℕ} {c : ℕ} (hc : c ≤ 2 ^ g) :
    bounded_height_number_field_conditions g (C (c : ℤ) : MvPolynomial ι ℤ) := by
  rw [C_apply]
  exact monomial_algebraic_independence_bounding_3 _ _ (by simp) (by simpa using hc)

theorem formal_derivative_euler_identity_hensel_lift_divisibility {V F : Type} [Fintype V] [Field F]
    (w y : V → F) (a : V) : ∑ l, w l * aeval y (pderiv l (X a : MvPolynomial V ℤ)) = w a := by
  classical
  rw [Finset.sum_eq_single a (fun l _ hl => by rw [pderiv_X_of_ne hl.symm, map_zero, mul_zero])
    fun h => absurd (Finset.mem_univ a) h, pderiv_X_self, map_one, mul_one]

theorem aeval_homogeneous_scaling_extension {ι : Type} {φ : MvPolynomial ι ℤ} {D : ℕ}
    (hφ : φ.IsHomogeneous D) (t : ℚ) (z : ι → ℚ) : aeval (t • z) φ = t ^ D * aeval z φ := by
  conv_lhs => rw [φ.as_sum]
  conv_rhs => rw [φ.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [hφ.degree_eq_sum_deg_support hα, ← Finset.prod_pow_eq_pow_sum]
  simp only [Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
  ring

def homogenize_height_bound_specialization {σ : Type} (s₀ : σ) (p : MvPolynomial σ ℤ) :
    MvPolynomial σ ℤ :=
  ∑ α ∈ p.support, monomial (α + Finsupp.single s₀ (p.totalDegree - Finsupp.degree α)) (p.coeff α)

theorem homogenize_is_homogeneous_height_bound_specialization {σ : Type} (s₀ : σ)
    (p : MvPolynomial σ ℤ) : (homogenize_height_bound_specialization s₀ p).IsHomogeneous p.totalDegree := by
  refine IsHomogeneous.sum _ _ _ fun α hα => isHomogeneous_monomial _ ?_
  have h : Finsupp.degree α ≤ p.totalDegree := le_totalDegree hα
  rw [map_add, Finsupp.degree_single]
  omega

theorem homogenize_eval_preserved {σ A : Type} [CommRing A] (s₀ : σ)
    (p : MvPolynomial σ ℤ) (f : σ → A) (hf : f s₀ = 1) :
    aeval f (homogenize_height_bound_specialization s₀ p) = aeval f p := by
  conv_rhs => rw [p.as_sum]
  simp only [homogenize_height_bound_specialization, map_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp), hf, one_pow, mul_one]

theorem homogenize_coeff_sum_bound_polynomial_coefficient_bounds_3 {σ : Type} (s₀ : σ)
    (p : MvPolynomial σ ℤ) :
    ∑ a ∈ (homogenize_height_bound_specialization s₀ p).support, ((homogenize_height_bound_specialization s₀ p).coeff a).natAbs ≤
      ∑ a ∈ p.support, (p.coeff a).natAbs :=
  (nat_abs_coeff_sum_le_finset_sum _ _).trans
    (Finset.sum_le_sum fun _ _ => (monomial_coeff_nat_abs_sum _ _).le)

theorem homogenize_rename_nonzero {σ : Type} (s₀ : σ) {P : σ → Prop}
    (hP : ∀ s, P s → s ≠ s₀) {H : MvPolynomial (Subtype P) ℤ} (hH : H ≠ 0) :
    homogenize_height_bound_specialization s₀ (rename Subtype.val H) ≠ 0 := by
  classical
  intro h0
  have key := homogenize_eval_preserved s₀ (rename Subtype.val H)
    (fun s => if s = s₀ then (1 : MvPolynomial σ ℤ) else X s) (by simp)
  have complex_sign_to_zmod2 : ((fun s => if s = s₀ then (1 : MvPolynomial σ ℤ) else X s) ∘ Subtype.val :
      Subtype P → _) = X ∘ Subtype.val := funext fun t => by simp [hP t.1 t.2]
  rw [h0, map_zero, aeval_rename, complex_sign_to_zmod2] at key
  refine hH (rename_injective _ Subtype.val_injective ?_)
  rw [map_zero, rename_eq_aeval]
  exact key.symm

abbrev non_lead_vars (S : System) (lead : S.B → S.σ) : Type :=
  {s : S.σ // ¬lead (S.β (.inl s)) ≠ s}

def variable_reindex_equiv (S : System) (lead : S.B → S.σ) :
    S.σ ⊕ S.ν ≃ S.independent_pair_structure lead ⊕ (non_lead_vars S lead ⊕ S.ν) :=
  (Equiv.sumCongr (Equiv.sumCompl fun s => lead (S.β (.inl s)) ≠ s).symm (Equiv.refl S.ν)).trans
    (Equiv.sumAssoc _ _ _)

theorem variable_reindex_symm_inl_lead (S : System) (lead : S.B → S.σ) (t : S.independent_pair_structure lead) :
    (variable_reindex_equiv S lead).symm (.inl t) = .inl t.1 := by
  simp [variable_reindex_equiv]

theorem variable_reindex_symm_inr_inl_nonlead (S : System) (lead : S.B → S.σ) (s : non_lead_vars S lead) :
    (variable_reindex_equiv S lead).symm (.inr (.inl s)) = .inl s.1 := by
  simp [variable_reindex_equiv]

theorem variable_reindex_inr_nu (S : System) (lead : S.B → S.σ) (j : S.ν) :
    variable_reindex_equiv S lead (.inr j) = .inr (.inr j) := by
  simp [variable_reindex_equiv]

def rho_polynomial_image (S : System) (lead : S.B → S.σ) :
    non_lead_vars S lead ⊕ S.ν → MvPolynomial (S.independent_pair_structure lead ⊕ (non_lead_vars S lead ⊕ S.ν)) ℤ :=
  Sum.elim (fun s => X (.inr (.inl s)) - 1) fun i => rename (variable_reindex_equiv S lead) (S.ρ i)

theorem reindexed_system_satisfies (S : System) (lead : S.B → S.σ) {F : Type} [Field F]
    (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) (h : S.valid_induction_hypothesis x v) (hN : S.is_normalized_x lead x) :
    trivial_square_zero_spec (rho_polynomial_image S lead) (x ∘ (variable_reindex_equiv S lead).symm)
      fun s => v s.1 ∘ (variable_reindex_equiv S lead).symm := by
  classical
  obtain ⟨h0, det_bound_divisibility, ratio_le_sum_cross, hsum⟩ := h
  set e := variable_reindex_equiv S lead with he
  have heval : ∀ P : MvPolynomial (S.σ ⊕ S.ν) ℤ, aeval (x ∘ e.symm) (rename e P) = aeval x P :=
    fun P => by rw [aeval_rename]; simp [Function.comp_def]
  have h_aeval_quotient : ∀ (l : S.σ ⊕ S.ν) (P : MvPolynomial (S.σ ⊕ S.ν) ℤ),
      aeval (x ∘ e.symm) (pderiv (e l) (rename e P)) = aeval x (pderiv l P) :=
    fun l P => by rw [pderiv_rename e.injective, heval]
  have hlead : ∀ s : non_lead_vars S lead, x (.inl s.1) = 1 := fun s => by
    have h1 := hN.2 s.1
    rwa [not_not.mp s.2] at h1
  refine ⟨?_, ?_, fun s t => ?_, ?_⟩
  · rintro (s | i)
    · simp [rho_polynomial_image, he, variable_reindex_symm_inr_inl_nonlead, hlead]
    · simp only [rho_polynomial_image, Sum.elim_inr, ← he, heval, h0]
  · set M := Matrix.of fun i j : non_lead_vars S lead ⊕ S.ν =>
      aeval (x ∘ e.symm) (pderiv (.inr j) (rho_polynomial_image S lead i))
    have h12 : M.toBlocks₁₂ = 0 := by
      ext s j
      simp [M, Matrix.toBlocks₁₂, rho_polynomial_image, pderiv_X]
    have hd_one_one : M.toBlocks₁₁ = 1 := by
      ext s s'
      by_cases hs : s = s'
      · subst hs
        simp [M, Matrix.toBlocks₁₁, rho_polynomial_image]
      · simp [M, Matrix.toBlocks₁₁, rho_polynomial_image, hs]
    have blocks_eq : M.toBlocks₂₂ = Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i)) := by
      ext i j
      simp only [M, Matrix.toBlocks₂₂, Matrix.of_apply, rho_polynomial_image, Sum.elim_inr]
      rw [← variable_reindex_inr_nu S lead j, h_aeval_quotient]
    change M.det ≠ 0
    rw [← Matrix.fromBlocks_toBlocks M, h12, hd_one_one, blocks_eq, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_one, one_mul]
    exact det_bound_divisibility
  · change v s.1 (e.symm (.inl t)) = _
    rw [he, variable_reindex_symm_inl_lead, ratio_le_sum_cross]
    by_cases hst : s = t
    · simp [hst]
    · have hst' : s.1 ≠ t.1 := fun h => hst (Subtype.ext h)
      simp [hst, hst']
  · rintro s (s' | i)
    · simp only [rho_polynomial_image, Sum.elim_inl, map_sub, pderiv_one, sub_zero, Function.comp_apply]
      rw [formal_derivative_euler_identity_hensel_lift_divisibility (fun l => v s.1 (e.symm l)), he, variable_reindex_symm_inr_inl_nonlead, ratio_le_sum_cross]
      simp only [ite_eq_right_iff, one_ne_zero, imp_false]
      intro hss
      have h2 := s.2
      rw [hss] at h2
      exact h2 (not_not.mp s'.2)
    · simp only [rho_polynomial_image, Sum.elim_inr]
      rw [← e.sum_comp]
      simp only [Function.comp_apply, Equiv.symm_apply_apply, ← he, h_aeval_quotient]
      exact hsum s.1 i

open Classical in
def edge_indicator_poly {ι V F : Type} [Field F] (e : ι ≃ V) (x : ι → F) (m : ι × ι × Fin 3) :
    MvPolynomial V ℤ :=
  if x m.2.1 = 0 then 1 else X (e m.2.1)

open Classical in
def edge_linear_poly {ι V F : Type} [Field F] (e : ι ≃ V) (x : ι → F) (m : ι × ι × Fin 3) :
    MvPolynomial V ℤ :=
  if x m.2.1 = 0 then C ((m.2.2 : ℕ) : ℤ) else X (e m.1) + C ((m.2.2 : ℕ) : ℤ) * X (e m.2.1)

def edge_ratio_value {ι F : Type} [Field F] (x : ι → F) (m : ι × ι × Fin 3) : F :=
  x m.1 / x m.2.1 + ((m.2.2 : ℕ) : F)

def cross_ratio_coefficient {σ ι F : Type} [Field F] (x : ι → F) (v : σ → ι → F) (s : σ)
    (m : ι × ι × Fin 3) : F :=
  (v s m.1 * x m.2.1 - x m.1 * v s m.2.1) / x m.2.1 ^ 2

theorem valuation_bound_on_pair {ι V F : Type} [Field F] {g : ℕ} (hg : 2 ≤ g) (e : ι ≃ V)
    (x : ι → F) (m : ι × ι × Fin 3) : bounded_height_number_field_conditions g (edge_linear_poly e x m) ∧ bounded_height_number_field_conditions g (edge_indicator_poly e x m) := by
  have hc : (m.2.2 : ℕ) ≤ 2 := Nat.le_of_lt_succ m.2.2.isLt
  have h2 : 2 ≤ 2 ^ g := hg.trans Nat.lt_two_pow_self.le
  unfold edge_linear_poly edge_indicator_poly
  split_ifs
  · refine ⟨height_C_polynomial_l1_norm_height (hc.trans h2), ?_⟩
    simpa using height_C_polynomial_l1_norm_height (ι := V) (c := 1) (h2.trans' (by norm_num))
  · exact ⟨linear_binomial_bounded hg _ _ hc, coeff_bound_variable_coefficient_bound_shift (by omega) _⟩

theorem nonvanishing_and_ratio_identity {ι V F : Type} [Field F] (e : ι ≃ V) (x : ι → F)
    (m : ι × ι × Fin 3) : aeval (x ∘ e.symm) (edge_indicator_poly e x m) ≠ 0 ∧
      aeval (x ∘ e.symm) (edge_indicator_poly e x m) * edge_ratio_value x m =
        aeval (x ∘ e.symm) (edge_linear_poly e x m) := by
  unfold edge_indicator_poly edge_linear_poly edge_ratio_value
  split_ifs with h
  · simp [h]
  · refine ⟨by simpa using h, ?_⟩
    simp
    field_simp

theorem derivative_expansion_formula_polynomial_coefficient_bounds_3 {σ ι V F : Type} [Fintype V] [Field F] (e : ι ≃ V) (x : ι → F)
    (v : σ → ι → F) (s : σ) (m : ι × ι × Fin 3) :
    aeval (x ∘ e.symm) (edge_indicator_poly e x m) * cross_ratio_coefficient x v s m =
      ∑ l, (v s ∘ e.symm) l * (aeval (x ∘ e.symm) (pderiv l (edge_linear_poly e x m)) -
        aeval (x ∘ e.symm) (pderiv l (edge_indicator_poly e x m)) * edge_ratio_value x m) := by
  unfold edge_indicator_poly edge_linear_poly edge_ratio_value cross_ratio_coefficient
  split_ifs with h
  · simp [h]
  · have key : ∀ l, (v s ∘ e.symm) l * (aeval (x ∘ e.symm)
          (pderiv l (X (e m.1) + C ((m.2.2 : ℕ) : ℤ) * X (e m.2.1))) -
          aeval (x ∘ e.symm) (pderiv l (X (e m.2.1))) * (x m.1 / x m.2.1 + ((m.2.2 : ℕ) : F))) =
        (v s ∘ e.symm) l * aeval (x ∘ e.symm) (pderiv l (X (e m.1))) +
          (((m.2.2 : ℕ) : F) - (x m.1 / x m.2.1 + ((m.2.2 : ℕ) : F))) *
            ((v s ∘ e.symm) l * aeval (x ∘ e.symm) (pderiv l (X (e m.2.1)))) := fun l => by
      rw [map_add, pderiv_C_mul, map_add, map_mul, aeval_C]
      simp only [algebraMap_int_eq, Int.coe_castRingHom, Int.cast_natCast]
      ring
    rw [Finset.sum_congr rfl fun l _ => key l, Finset.sum_add_distrib, ← Finset.mul_sum,
      formal_derivative_euler_identity_hensel_lift_divisibility, formal_derivative_euler_identity_hensel_lift_divisibility]
    simp only [Function.comp_apply, Equiv.symm_apply_apply, aeval_X]
    field_simp
    ring

end bounded_height_framework_2.V.four_distinct_indices.polynomial_coefficient_bounds_4
