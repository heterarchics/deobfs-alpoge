module
public import Proofs.transcendence_wronskian_heights
public import Proofs.fast_growing_dependence_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework.V.pointed_stalk_hom
variable {K F : Type} [Field K] [Field F] (z : bounded_height_framework.V.pointed_stalk_hom K F)

theorem val_agrees_with_phi_height_bound_roth_theorem_2 {u : K} (hu : u ∈ z.A) : z.val u = z.φ ⟨u, hu⟩ := by
  simp [bounded_height_framework.V.pointed_stalk_hom.val, hu]

theorem valuation_zero_at_zero_valuation_residue_field_approximation : z.val 0 = 0 := by
  rw [z.val_agrees_with_phi_height_bound_roth_theorem_2 z.A.zero_mem]
  exact map_zero z.φ

theorem ring_hom_preserves_one_discriminant_height_main : z.val 1 = 1 := by
  rw [z.val_agrees_with_phi_height_bound_roth_theorem_2 z.A.one_mem]
  exact map_one z.φ

theorem val_nat (n : ℕ) : z.val (n : K) = n := by
  rw [z.val_agrees_with_phi_height_bound_roth_theorem_2 (natCast_mem z.A n)]
  exact (congrArg z.φ (Subtype.ext (by simp))).trans (map_natCast z.φ n)

theorem val_int (n : ℤ) : z.val (n : K) = n := by
  rw [z.val_agrees_with_phi_height_bound_roth_theorem_2 (intCast_mem z.A n)]
  exact (congrArg z.φ (Subtype.ext (by simp))).trans (map_intCast z.φ n)

theorem val_add_height_bound_valuation_framework {u v : K} (hu : u ∈ z.A) (frame_derivative_formula : v ∈ z.A) : z.val (u + v) = z.val u + z.val v := by
  rw [z.val_agrees_with_phi_height_bound_roth_theorem_2 hu, z.val_agrees_with_phi_height_bound_roth_theorem_2 frame_derivative_formula, z.val_agrees_with_phi_height_bound_roth_theorem_2 (z.A.add_mem hu frame_derivative_formula), ← map_add]
  rfl

theorem valuation_val_mul {u v : K} (hu : u ∈ z.A) (frame_derivative_formula : v ∈ z.A) : z.val (u * v) = z.val u * z.val v := by
  rw [z.val_agrees_with_phi_height_bound_roth_theorem_2 hu, z.val_agrees_with_phi_height_bound_roth_theorem_2 frame_derivative_formula, z.val_agrees_with_phi_height_bound_roth_theorem_2 (z.A.mul_mem hu frame_derivative_formula), ← map_mul]
  rfl

theorem ring_hom_preserves_pow_discriminant_height_main {u : K} (hu : u ∈ z.A) (n : ℕ) : z.val (u ^ n) = z.val u ^ n := by
  rw [z.val_agrees_with_phi_height_bound_roth_theorem_2 hu, z.val_agrees_with_phi_height_bound_roth_theorem_2 (pow_mem hu n), ← map_pow]
  rfl

end bounded_height_framework.V.pointed_stalk_hom

namespace valuation_height_bounds_3.derivations_and_power_series_independence.algebraic_independence_bounding.main_bad_set_prop_height_bound_main_4
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

theorem nonarchimedean_sum_bound_height_bounds_finite_places {F ι : Type} [Field F] {v : AbsoluteValue F ℝ}
    (frame_derivative_formula : IsNonarchimedean v) (s : Finset ι) (f : ι → F) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, v (f i) ≤ C) : v (∑ i ∈ s, f i) ≤ C :=
  Finset.sum_induction f (fun x => v x ≤ C) (fun a b ha hb => (frame_derivative_formula a b).trans (max_le ha hb))
    (by simpa using hC) h

theorem abs_int_le_nat_abs {F : Type} [Field F] (v : AbsoluteValue F ℝ) (c : ℤ) :
    v (c : F) ≤ c.natAbs ∧ (IsNonarchimedean v → v (c : F) ≤ 1) := by
  refine ⟨?_, fun frame_derivative_formula => frame_derivative_formula.apply_intCast_le_one (by simp) (map_one v) (fun a => map_neg_eq_map v a)⟩
  rw [← v.apply_natAbs_eq]
  exact v.apply_nat_le_self _

theorem aeval_bound_by_degree {F σ : Type} [Field F] (v : AbsoluteValue F ℝ) {P : MvPolynomial σ ℤ}
    {g : ℕ} (hP : bounded_height_number_field_structure g P) (x : σ → F) {N : ℝ} (hN : 1 ≤ N) (hx : ∀ i, v (x i) ≤ N) :
    v (aeval x P) ≤ 2 ^ g * N ^ g ∧ (IsNonarchimedean v → v (aeval x P) ≤ N ^ g) := by
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := zero_le_one.trans hN
  have hmono : ∀ a ∈ P.support, v (a.prod fun i k => x i ^ k) ≤ N ^ g := by
    intro a ha
    rw [Finsupp.prod, map_prod]
    calc ∏ i ∈ a.support, v (x i ^ a i) ≤ ∏ i ∈ a.support, N ^ a i :=
          Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => by
            rw [map_pow]; exact pow_le_pow_left₀ (by positivity) (hx i) _
      _ = N ^ (∑ i ∈ a.support, a i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ N ^ g := pow_le_pow_right₀ hN ((le_totalDegree ha).trans hP.1)
  have log_height_bound : ∀ a ∈ P.support,
      v (aeval x (monomial a (P.coeff a))) ≤ (P.coeff a).natAbs * N ^ g ∧
        (IsNonarchimedean v → v (aeval x (monomial a (P.coeff a))) ≤ N ^ g) := by
    intro a ha
    rw [aeval_monomial, map_mul, algebraMap_int_eq, eq_intCast]
    have hc := abs_int_le_nat_abs v (P.coeff a)
    refine ⟨mul_le_mul hc.1 (hmono a ha) (by positivity) (by positivity), fun frame_derivative_formula => ?_⟩
    calc v (P.coeff a : F) * v (a.prod fun i k => x i ^ k) ≤ 1 * N ^ g :=
          mul_le_mul (hc.2 frame_derivative_formula) (hmono a ha) (by positivity) zero_le_one
      _ = N ^ g := one_mul _
  have hsum : aeval x P = ∑ a ∈ P.support, aeval x (monomial a (P.coeff a)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  rw [hsum]
  refine ⟨?_, fun frame_derivative_formula =>
    nonarchimedean_sum_bound_height_bounds_finite_places frame_derivative_formula _ _ (by positivity) fun a ha => (log_height_bound a ha).2 frame_derivative_formula⟩
  calc v (∑ a ∈ P.support, aeval x (monomial a (P.coeff a)))
      ≤ ∑ a ∈ P.support, v (aeval x (monomial a (P.coeff a))) := v.sum_le _ _
    _ ≤ ∑ a ∈ P.support, ((P.coeff a).natAbs : ℝ) * N ^ g :=
        Finset.sum_le_sum fun a ha => (log_height_bound a ha).1
    _ = ((∑ a ∈ P.support, (P.coeff a).natAbs : ℕ) : ℝ) * N ^ g := by
        push_cast; rw [Finset.sum_mul]
    _ ≤ 2 ^ g * N ^ g := by
        gcongr
        exact_mod_cast hP.2

theorem valuation_commutes_with_aeval_algebraic_independence_derivations_2 {K F σ : Type} [Field K] [Field F] (φ : bounded_height_framework.V.pointed_stalk_hom K F) (x : σ → K)
    (hx : ∀ i, x i ∈ φ.A) (P : MvPolynomial σ ℤ) :
    aeval x P ∈ φ.A ∧ φ.val (aeval x P) = aeval (fun i => φ.val (x i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h : aeval x (C a) = ((a : K)) := by simp
    have h' : aeval (fun i => φ.val (x i)) (C a) = ((a : F)) := by simp
    rw [h, h']
    refine ⟨intCast_mem φ.A a, ?_⟩
    rw [φ.val_agrees_with_phi_height_bound_roth_theorem_2 (intCast_mem φ.A a)]
    exact (congrArg φ.φ (Subtype.ext (by simp))).trans (map_intCast φ.φ a)
  | add p q hp hq =>
    obtain ⟨hp1, hp2⟩ := hp
    obtain ⟨integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩ := hq
    rw [map_add, map_add, ← hp2, ← norm_inv_two_rat_le_one]
    refine ⟨φ.A.add_mem hp1 integral_valued_implies_bounded_denominator, ?_⟩
    rw [φ.val_agrees_with_phi_height_bound_roth_theorem_2 (φ.A.add_mem hp1 integral_valued_implies_bounded_denominator), φ.val_agrees_with_phi_height_bound_roth_theorem_2 hp1, φ.val_agrees_with_phi_height_bound_roth_theorem_2 integral_valued_implies_bounded_denominator]
    exact map_add φ.φ ⟨_, hp1⟩ ⟨_, integral_valued_implies_bounded_denominator⟩
  | mul_X p i hp =>
    obtain ⟨hp1, hp2⟩ := hp
    rw [map_mul, map_mul, aeval_X, aeval_X, ← hp2]
    refine ⟨φ.A.mul_mem hp1 (hx i), ?_⟩
    rw [φ.val_agrees_with_phi_height_bound_roth_theorem_2 (φ.A.mul_mem hp1 (hx i)), φ.val_agrees_with_phi_height_bound_roth_theorem_2 hp1, φ.val_agrees_with_phi_height_bound_roth_theorem_2 (hx i)]
    exact map_mul φ.φ ⟨_, hp1⟩ ⟨_, hx i⟩

theorem val_sum_on_A {K F ι : Type} [Field K] [Field F] (φ : bounded_height_framework.V.pointed_stalk_hom K F) (s : Finset ι)
    (f : ι → K) (hf : ∀ i, f i ∈ φ.A) :
    (∑ i ∈ s, f i) ∈ φ.A ∧ φ.val (∑ i ∈ s, f i) = ∑ i ∈ s, φ.val (f i) := by
  simpa using valuation_commutes_with_aeval_algebraic_independence_derivations_2 φ f hf (∑ i ∈ s, X i)

theorem val_map_det {K F : Type} [Field K] [Field F] (φ : bounded_height_framework.V.pointed_stalk_hom K F) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (hM : ∀ i j, M i j ∈ φ.A) :
    M.det ∈ φ.A ∧ φ.val M.det = (Matrix.of fun i j => φ.val (M i j)).det := by
  let N : Matrix (Fin n) (Fin n) φ.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have hN : M.det = φ.A.subtype N.det := by
    rw [RingHom.map_det]
    congr 1
  refine ⟨hN ▸ N.det.2, ?_⟩
  rw [φ.val_agrees_with_phi_height_bound_roth_theorem_2 (hN ▸ N.det.2)]
  have : (⟨M.det, hN ▸ N.det.2⟩ : φ.A) = N.det := Subtype.ext hN
  rw [this, RingHom.map_det]
  congr 1
  ext i j
  simp [N, φ.val_agrees_with_phi_height_bound_roth_theorem_2 (hM i j)]

theorem cauchy_binet_det {R : Type} [CommRing R] {n : ℕ} {κ : Type} [Fintype κ] (α : Fin n → κ → R)
    (V : κ → Fin n → R) :
    (Matrix.of fun i j => ∑ c, α i c * V c j).det =
      ∑ L : Fin n → κ, (∏ i, α i (L i)) * (Matrix.of fun i j => V (L i) j).det := by
  classical
  have h : (Matrix.of fun i j => ∑ c, α i c * V c j) = fun i => ∑ c, α i c • V c := by
    ext i j; simp [Finset.sum_apply]
  rw [h]
  have := (Matrix.detRowAlternating (R := R) (n := Fin n)).toMultilinearMap.map_sum
    (fun i c => α i c • V c)
  change Matrix.detRowAlternating _ = _
  rw [← AlternatingMap.coe_multilinearMap, this]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  rfl

theorem absval_det_factorization_bound {F κ : Type} [Field F] [Fintype κ] (v : AbsoluteValue F ℝ) {n : ℕ}
    (α : Fin n → κ → F) (V : κ → Fin n → F) {A algebraic_structure_data_centralizer_adjoin_approximation : ℝ} (h_poly_coeff_nonneg : 0 ≤ A) (hA : ∀ i c, v (α i c) ≤ A)
    (omega1_relation : 0 ≤ algebraic_structure_data_centralizer_adjoin_approximation) (hM : ∀ L : Fin n → κ, v (Matrix.of fun i j => V (L i) j).det ≤ algebraic_structure_data_centralizer_adjoin_approximation) :
    v (Matrix.of fun i j => ∑ c, α i c * V c j).det ≤ (Fintype.card κ : ℝ) ^ n * (A ^ n * algebraic_structure_data_centralizer_adjoin_approximation) ∧
      (IsNonarchimedean v → v (Matrix.of fun i j => ∑ c, α i c * V c j).det ≤ A ^ n * algebraic_structure_data_centralizer_adjoin_approximation) := by
  have log_height_bound : ∀ L : Fin n → κ,
      v ((∏ i, α i (L i)) * (Matrix.of fun i j => V (L i) j).det) ≤ A ^ n * algebraic_structure_data_centralizer_adjoin_approximation := by
    intro L
    rw [map_mul, map_prod]
    refine mul_le_mul ?_ (hM L) (by positivity) (by positivity)
    calc ∏ i, v (α i (L i)) ≤ ∏ _i : Fin n, A :=
          Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => hA i _
      _ = A ^ n := by simp
  rw [cauchy_binet_det]
  refine ⟨?_, fun frame_derivative_formula => nonarchimedean_sum_bound_height_bounds_finite_places frame_derivative_formula _ _ (by positivity) fun L _ => log_height_bound L⟩
  calc v (∑ L : Fin n → κ, (∏ i, α i (L i)) * (Matrix.of fun i j => V (L i) j).det)
      ≤ ∑ L : Fin n → κ, v ((∏ i, α i (L i)) * (Matrix.of fun i j => V (L i) j).det) :=
        v.sum_le _ _
    _ ≤ ∑ _L : Fin n → κ, A ^ n * algebraic_structure_data_centralizer_adjoin_approximation := Finset.sum_le_sum fun L _ => log_height_bound L
    _ = (Fintype.card κ : ℝ) ^ n * (A ^ n * algebraic_structure_data_centralizer_adjoin_approximation) := by simp

end valuation_height_bounds_3.derivations_and_power_series_independence.algebraic_independence_bounding.main_bad_set_prop_height_bound_main_4
