module
public import Proofs.dim_reduction_torsion
public import Proofs.approximation_degree_bounds
public import Proofs.frobenius_fixed_points

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.torsion_annihilator_degree_bounds
open MvPolynomial bounded_polynomial_transfer

private theorem card_finite_interval_le_m {g q E C composite_bound_approximation_framework l b d J k K e Z D : ℕ} (hK : K = 16 * g ^ 3)
    (he : e = K * J + Z)
    (fourier_parity : 1 ≤ E) (hE : E ≤ 2 ^ g) (integral_valued_implies_bounded_denominator : 1 ≤ q) (hq : q ≤ 2 ^ g) (hd : d ≤ g)
    (hD : D = E ^ (3 * K + 2) * (q ^ J) ^ K * (E ^ 4) ^ e)
    (morphism_evaluation_at_points : composite_bound_approximation_framework * l ^ ((b + 1) * g) * C ^ g * 2 ^ ((3 * K + 2) * g ^ 3) < Z)
    (hk : l ^ k ≤ l * (C * D ^ d)) :
    composite_bound_approximation_framework * (l ^ (k + b)) ^ g < 2 ^ (e * (K + 1)) := by
  have hD1 : 1 ≤ D := by
    rw [hD]
    exact Nat.mul_pos (Nat.mul_pos (pow_pos fourier_parity _) (pow_pos (pow_pos integral_valued_implies_bounded_denominator _) _))
      (pow_pos (pow_pos fourier_parity _) _)
  have h_d_in_adjoin : D ≤ (2 ^ g) ^ (3 * K + 2 + J * K + 4 * e) := by
    calc D = E ^ (3 * K + 2) * (q ^ J) ^ K * (E ^ 4) ^ e := hD
      _ ≤ (2 ^ g) ^ (3 * K + 2) * ((2 ^ g) ^ J) ^ K * ((2 ^ g) ^ 4) ^ e := by gcongr
      _ = (2 ^ g) ^ (3 * K + 2 + J * K + 4 * e) := by ring
  have hA : (C * D ^ d) ^ g ≤ C ^ g * 2 ^ (g ^ 3 * (3 * K + 2 + J * K + 4 * e)) := by
    calc (C * D ^ d) ^ g = C ^ g * D ^ (d * g) := by ring
      _ ≤ C ^ g * D ^ (g * g) := by gcongr
      _ ≤ C ^ g * ((2 ^ g) ^ (3 * K + 2 + J * K + 4 * e)) ^ (g * g) := by gcongr
      _ = C ^ g * 2 ^ (g ^ 3 * (3 * K + 2 + J * K + 4 * e)) := by ring
  have hJK : J * K ≤ e := by rw [he, mul_comm J]; exact Nat.le_add_right _ _
  have exp_nilpotent_intertiner : e + g ^ 3 * (J * K + 4 * e) ≤ e * (K + 1) := by
    have h1 : g ^ 3 * (J * K) ≤ g ^ 3 * e := Nat.mul_le_mul_left _ hJK
    subst hK
    have key : ∀ G e J : ℕ, G * (J * (16 * G)) ≤ G * e →
        e + G * (J * (16 * G) + 4 * e) ≤ e * (16 * G + 1) :=
      fun G e J h => by nlinarith [h, Nat.zero_le (G * e)]
    exact key _ _ _ h1
  have h_comap_ker : composite_bound_approximation_framework * l ^ ((b + 1) * g) * C ^ g * 2 ^ ((3 * K + 2) * g ^ 3) < 2 ^ e :=
    morphism_evaluation_at_points.trans_le ((he ▸ Nat.le_add_left Z (K * J)).trans Nat.lt_two_pow_self.le)
  calc composite_bound_approximation_framework * (l ^ (k + b)) ^ g = composite_bound_approximation_framework * l ^ (b * g) * (l ^ k) ^ g := by ring
    _ ≤ composite_bound_approximation_framework * l ^ (b * g) * (l * (C * D ^ d)) ^ g := by gcongr
    _ = composite_bound_approximation_framework * l ^ ((b + 1) * g) * (C * D ^ d) ^ g := by ring
    _ ≤ composite_bound_approximation_framework * l ^ ((b + 1) * g) * (C ^ g * 2 ^ (g ^ 3 * (3 * K + 2 + J      * K + 4 * e))) := by gcongr
    _ = composite_bound_approximation_framework * l ^ ((b + 1) * g) * C ^ g * 2 ^ ((3 * K + 2) * g ^ 3) *
        2 ^ (g ^ 3 * (J * K + 4 * e)) := by ring
    _ < 2 ^ e * 2 ^ (g ^ 3 * (J * K + 4 * e)) := Nat.mul_lt_mul_of_pos_right    h_comap_ker (by positivity)
    _ ≤ 2 ^ (e * (K + 1)) := by rw [← pow_add]; exact Nat.pow_le_pow_right      (by norm_num) exp_nilpotent_intertiner

private theorem add_two_le_pow_two {g : ℕ} (hg : 2 ≤ g) : g + 2 ≤ 2 ^ g := by
  have h1 : g - 2 < 2 ^ (g - 2) := Nat.lt_two_pow_self
  have h4 : 2 ^ (g - 2) * 2 ^ 2 = 2 ^ g := by rw [← pow_add, Nat.sub_add_cancel hg]
  omega

variable {κ : Type} [Field κ] {r n : ℕ}
  {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ} {V : Type} [AddCommGroup V]
  (c : coordinate_function_structure law V)

theorem torsion_annihilator_polynomial_existence (total_coeff_degree : bounded_degree_span_2) {g q : ℕ} (hq : 2 ≤ q) (hrq : r + q ≤ g) (analyticity_hyp : law_total_degree law ≤ g)
    (π : Module.End ℤ V) (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) {W : Type} [AddCommGroup W]
    (s : Module.End ℤ W) (φ : W →+ V) (hφ : ∀ w, φ (s w) = π (φ w)) (gauss_valuation_on_polynomials : divisible_subgroup (⊤ : AddSubgroup W))
    (bound_helper : ∀ w : W, IsOfFinAddOrder w) (hfin : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite) {composite_bound_approximation_framework : ℕ}
    (h_extend_w : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.ncard ≤ composite_bound_approximation_framework * m ^ g) (kernel_nonzero : ∃ w, φ w ≠ 0) :
    ∃ C₀ : ℕ, ∀ J : ℕ, 0 < J → ∃ ψ : Polynomial ℤ, ψ ≠ 0 ∧ ψ.natDegree ≤ 16 * g ^ 3 ∧
      (∀ i, |ψ.coeff i| < 2 ^ (16 * g ^ 3 * J + C₀)) ∧
      dim c (⇑(Polynomial.aeval (π ^ J) ψ) '' Set.range φ) < dim c (Set.range φ) := by
  classical
  obtain ⟨C, valuation_compat_4, hC⟩ := order_bound_from_dim_reduction c total_coeff_degree φ
  obtain ⟨l, b, w₀, hl, h_nsmul_eq_zero, -, add_order_eq_n⟩ := prime_power_torsion_witness φ bound_helper kernel_nonzero
  have hg : 2 ≤ g := by omega
  have hdim : dim c (Set.range φ) ≤ g := by
    have : dim c (Set.range φ) ≤ r + 1 := by unfold dim; exact Nat.findGreatest_le _
    omega
  have hE : law_total_degree law + 2 ≤ 2 ^ g := (Nat.add_le_add_right analyticity_hyp 2).trans (add_two_le_pow_two hg)
  have norm_inv_two_rat_le_one : q ≤ 2 ^ g := (show q ≤ g by omega).trans Nat.lt_two_pow_self.le
  refine ⟨composite_bound_approximation_framework * l ^ ((b + 1) * g) * C ^ g * 2 ^ ((3 * (16 * g ^ 3) + 2) * g ^ 3) + 1, fun J left_kernel_of_one_minus_eps => ?_⟩
  set Z := composite_bound_approximation_framework * l ^ ((b + 1) * g) * C ^ g * 2 ^ ((3 * (16 * g ^ 3) + 2) * g ^ 3) + 1 with morphism_evaluation_at_points
  set K := 16 * g ^ 3 with hK
  set e := K * J + Z with he
  set D := (law_total_degree law + 2) ^ (3 * K + 2) * (q ^ J) ^ K * ((law_total_degree law + 2) ^ 4) ^ e with hD
  have hD0 : 0 < D := by positivity
  set A := C * D ^ dim c (Set.range φ) with hA
  have h_poly_coeff_nonneg : 0 < A := by positivity
  set k := Nat.log l A + 1 with hk
  have integral_sq_bound : A < l ^ k := Nat.lt_pow_succ_log_self hl.one_lt A
  have h_mul_le_mul_20 : l ^ k ≤ l * A := by
    rw [hk, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left l (Nat.pow_log_le_self l h_poly_coeff_nonneg.ne')
  obtain ⟨w, -, hw⟩ := gauss_valuation_on_polynomials (l ^ k) (pow_ne_zero _ hl.ne_zero) w₀ (AddSubgroup.mem_top _)
  let B : AddSubgroup W :=
    { carrier := {x | l ^ (k + b) • x = 0}
      add_mem' := fun {x y} hx hy => by simp_all [smul_add]
      zero_mem' := by simp
      neg_mem' := fun {x} hx => by simp_all [smul_neg] }
  have : Finite B := (hfin _ (pow_ne_zero _ hl.ne_zero)).to_subtype
  have hB : ∀ x ∈ B, (s ^ J) x ∈ B := fun x hx => by
    change l ^ (k + b) • (s ^ J) x = 0
    rw [← map_nsmul, show l ^ (k + b) • x = 0 from hx, map_zero]
  have hwB : w ∈ B := by
    change l ^ (k + b) • w = 0
    rw [pow_add, mul_comm, ← smul_smul, hw, h_nsmul_eq_zero]
  have hcard : Nat.card B < 2 ^ (e * (K + 1)) := by
    have h1 : Nat.card B ≤ composite_bound_approximation_framework * (l ^ (k + b)) ^ g := h_extend_w _ (pow_ne_zero _ hl.ne_zero)
    exact h1.trans_lt (card_finite_interval_le_m hK he (by omega) hE (by omega) norm_inv_two_rat_le_one hdim hD (Nat.lt_succ_self _) h_mul_le_mul_20)
  obtain ⟨ψ, psi_zero_eq, h_psi_compat, h_psi_alg_map, h_psi_orthogonality⟩ := poincare_existence_small_coeff_poly (s ^ J) B hB hwB K e hcard
  refine ⟨ψ, psi_zero_eq, h_psi_compat, h_psi_alg_map, ?_⟩
  have coefficients_realizable_as_mvpolynomials : bounded_polynomial_transfer_2 c ⇑(Polynomial.aeval (π ^ J) ψ) D :=
    polynomial_aeval_approximation c (Nat.one_le_pow _ _ (by omega)) (π ^ J)
      (fun _ _ h => frobenius_rational_polynomial.iterate_frobenius_power_rule c hπ J h) K e ψ h_psi_compat h_psi_alg_map
  have hcomm : ∀ x, φ ((s ^ J) x) = (π ^ J) (φ x) := fun x => by
    simpa using (aeval_commutes_with_module_hom s π φ hφ (Polynomial.X ^ J) x).symm
  have ht₀ : Polynomial.aeval (π ^ J) ψ (φ w) = 0 := by
    rw [aeval_commutes_with_module_hom (s ^ J) (π ^ J) φ hcomm ψ w, h_psi_orthogonality, map_zero]
  exact hC D (Polynomial.aeval (π ^ J) ψ).toAddMonoidHom hD0 coefficients_realizable_as_mvpolynomials (φ w) ⟨w, rfl⟩ ht₀
    (integral_sq_bound.trans (add_order_eq_n k w hw))

end valuation_height_bounds_3.derivation_height_main.torsion_annihilator_degree_bounds
