module
public import Proofs.modular_form_approximation
public import Proofs.q_expansion_algebra
public import Proofs.product_vanishing_factor
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups


@[expose] public section

namespace ModularForm

open UpperHalfPlane Function.Periodic
open scoped MatrixGroups

open CongruenceSubgroup

def weakly_modular_form_space (N β : ℕ) : Submodule ℂ (ℍ → ℂ) where
  carrier := {f | (∀ γ ∈ Gamma N, ∀ τ, f (γ • τ) = f τ) ∧
    ∀ γ : SL(2, ℤ), ∃ c : ℕ → ℂ, hasSum_qexp_modular_form N β c fun τ ↦ f (γ • τ)}
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine ⟨fun γ hγ τ ↦ by rw [Pi.add_apply, Pi.add_apply, hf γ hγ τ, hg γ hγ τ], fun γ ↦ ?_⟩
    obtain ⟨c, hc⟩ := hf' γ
    obtain ⟨d, hd⟩ := hg' γ
    exact ⟨c + d, fun τ ↦ by simpa [mul_add, add_mul] using (hc τ).add (hd τ)⟩
  zero_mem' := ⟨fun _ _ _ ↦ rfl, fun _ ↦ ⟨0, fun τ ↦ by simp⟩⟩
  smul_mem' := by
    rintro a f ⟨hf, hf'⟩
    refine ⟨fun γ hγ τ ↦ by rw [Pi.smul_apply, Pi.smul_apply, hf γ hγ τ], fun γ ↦ ?_⟩
    obtain ⟨c, hc⟩ := hf' γ
    refine ⟨fun n ↦ a * c n, fun τ ↦ ?_⟩
    convert (hc τ).mul_left a using 1
    · funext n
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      ring
    · simp only [Pi.smul_apply, smul_eq_mul]
      ring

private lemma q_expansion_coefficients_unique {N β : ℕ} (hN : 0 < N) {c d : ℕ → ℂ} {g : ℍ → ℂ}
    (hc : hasSum_qexp_modular_form N β c g) (hd : hasSum_qexp_modular_form N β d g) : c = d := by
  funext n
  refine sub_eq_zero.mp (qparam_hassum_zero_implies_coeff_zero hN (d := c - d) (fun τ ↦ ?_) n)
  simpa [sub_mul] using (hc τ).sub (hd τ)

private lemma product_q_expansion_has_sum {ι : Type*} (s : Finset ι) {N β : ℕ} {F : ι → ℍ → ℂ}
    {c : ι → ℕ → ℂ} (hF : ∀ i, hasSum_qexp_modular_form N β (c i) (F i)) (τ : ℍ) :
    HasSum (fun n ↦ PowerSeries.coeff n (∏ i ∈ s, PowerSeries.mk (c i)) * qParam N τ ^ n)
      (qParam N τ ^ (s.card * β) * ∏ i ∈ s, F i τ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasSum_single (f := fun n ↦ PowerSeries.coeff n (1 : PowerSeries ℂ) *
      qParam N τ ^ n) 0 (fun n hn ↦ by simp [PowerSeries.coeff_one, hn])
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hj' : HasSum (fun n ↦ c j n * qParam N τ ^ n) (qParam N τ ^ β * F j τ) := by
      simpa using hF j τ
    simp_rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk]
    convert hassum_cauchy_product hj' ih using 1
    rw [add_mul, one_mul, pow_add]
    ring

theorem vanishing_modular_form_dedekind_eta {N β : ℕ} (hN : 0 < N) {f : ℍ → ℂ}
    (hf : f ∈ weakly_modular_form_space N β) {c : ℕ → ℂ} (hc : hasSum_qexp_modular_form N β c f)
    (house_zero_eq_zero_house_function_and_theta_polynomials : ∀ n ≤ (Gamma N).index * β, c n = 0) : f = 0 := by
  classical
  obtain ⟨hinv, exp_nilpotent_intertiner⟩ := hf
  have : NeZero N := ⟨hN.ne'⟩
  have : (Gamma N).Normal := Gamma_normal (N := N)
  set μ := (Gamma N).index with hμ
  let Q := SL(2, ℤ) ⧸ Gamma N
  let : Fintype Q := Fintype.ofFinite Q
  have main_bound_applied : ∀ a b : SL(2, ℤ), (QuotientGroup.mk a : Q) = QuotientGroup.mk b →
      ∀ τ : ℍ, f (a • τ) = f (b • τ) := by
    intro a b hab τ
    have hmem : b * a⁻¹ ∈ Gamma N := by
      have h := (inferInstance : (Gamma N).Normal).conj_mem _ (QuotientGroup.eq.mp hab) a
      simpa [mul_assoc] using h
    rw [show b = b * a⁻¹ * a by group, mul_smul, hinv _ hmem]
  choose d hd using fun x : Q ↦ exp_nilpotent_intertiner (Quotient.out x)
  let F : Q → ℍ → ℂ := fun x τ ↦ f (Quotient.out x • τ)
  have prod_sl2_invariant : ∀ (δ : SL(2, ℤ)) (τ : ℍ), ∏ x, F x (δ • τ) = ∏ x, F x τ := by
    intro δ τ
    calc ∏ x, F x (δ • τ) = ∏ x, F (x * (QuotientGroup.mk δ : Q)) τ := by
          refine Finset.prod_congr rfl fun x _ ↦ ?_
          simp only [F]
          rw [← mul_smul]
          refine main_bound_applied _ _ ?_ τ
          rw [QuotientGroup.out_eq', QuotientGroup.mk_mul, QuotientGroup.out_eq']
      _ = ∏ x, F x τ := Fintype.prod_equiv (Equiv.mulRight (QuotientGroup.mk δ : Q)) _ _
          fun _ ↦ rfl
  have house_one_le_one_house_function_and_theta_polynomials : d 1 = c := by
    have spectrum_map_composition_2 : F 1 = f := funext fun τ ↦ by
      rw [show F 1 τ = f (Quotient.out (1 : Q) • τ) from rfl,
        main_bound_applied _ 1 (by rw [QuotientGroup.out_eq', QuotientGroup.mk_one]) τ, one_smul]
    have h1 : hasSum_qexp_modular_form N β (d 1) (F 1) := hd 1
    rw [spectrum_map_composition_2] at h1
    exact q_expansion_coefficients_unique hN h1 hc
  have hcard : (Finset.univ : Finset Q).card = μ := by
    rw [Finset.card_univ, hμ, Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  have ideal_restriction_norm_bound : ∀ m ≤ μ * β,
      PowerSeries.coeff m (∏ x, PowerSeries.mk (d x)) = 0 := by
    have hdvd : (PowerSeries.X : PowerSeries ℂ) ^ (μ * β + 1) ∣ ∏ x, PowerSeries.mk (d x) :=
      (PowerSeries.X_pow_dvd_iff.mpr fun m hm ↦ by
        simp [house_one_le_one_house_function_and_theta_polynomials, house_zero_eq_zero_house_function_and_theta_polynomials m (Nat.lt_succ_iff.mp hm)]).trans
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ 1))
    exact fun m hm ↦ PowerSeries.X_pow_dvd_iff.mp hdvd m (Nat.lt_succ_of_le hm)
  set e : ℕ → ℂ := fun n ↦ PowerSeries.coeff (n + μ * β) (∏ x, PowerSeries.mk (d x)) with e_def
  have he : hasSum_qexp_modular_form N 0 e fun τ ↦ ∏ x, F x τ := by
    intro τ
    have h1 := product_q_expansion_has_sum Finset.univ hd τ
    rw [hcard, ← hasSum_nat_add_iff' (μ * β),
      Finset.sum_eq_zero fun i hi ↦ by
        rw [ideal_restriction_norm_bound i (Finset.mem_range.mp hi).le, zero_mul], sub_zero] at h1
    have hq : qParam N τ ^ (μ * β) ≠ 0 := pow_ne_zero _ (qParam_ne_zero _)
    convert h1.div_const (qParam N τ ^ (μ * β)) using 1
    · funext n
      rw [Algebra.algebraMap_self, RingHom.id_apply, pow_add, ← mul_assoc,
        mul_div_cancel_right₀ _ hq]
    · rw [pow_zero, one_mul, mul_div_cancel_left₀ _ hq]
  obtain ⟨P, hPdeg, -, hP⟩ := qexp_modular_form_polynomial_approximation (A := ℂ) ⊤ hN prod_sl2_invariant
    (fun _ ↦ Submodule.mem_top) he
  have hconst : ∀ τ, ∏ x, F x τ = P.coeff 0 := by
    intro τ
    rw [hP τ, Polynomial.eq_C_of_natDegree_le_zero (p := P) (by simpa using hPdeg)]
    simp
  have he0 : e 0 = P.coeff 0 := by
    refine sub_eq_zero.mp ?_
    have hsum : ∀ τ : ℍ, HasSum (fun n ↦ (e n - if n = 0 then P.coeff 0 else 0) *
        qParam N τ ^ n) 0 := by
      intro τ
      have h1 := he τ
      simp only [pow_zero, one_mul, hconst τ] at h1
      have h2 : HasSum (fun n ↦ (if n = 0 then P.coeff 0 else 0) * qParam N τ ^ n) (P.coeff 0) := by
        convert hasSum_ite_eq 0 (P.coeff 0) using 1
        funext n
        split_ifs with hn <;> simp [hn]
      convert h1.sub h2 using 1
      · funext n
        rw [Algebra.algebraMap_self, RingHom.id_apply, sub_mul]
      · rw [sub_self]
    simpa using qparam_hassum_zero_implies_coeff_zero hN hsum 0
  have h_valuation_norm : ∀ τ, ∏ x ∈ Finset.univ, F x τ = 0 := fun τ ↦ by
    rw [hconst, ← he0]
    exact ideal_restriction_norm_bound (0 + μ * β) (by omega)
  obtain ⟨x, -, hx⟩ := hasSum_qexp_modular_form.product_vanishes_implies_factor_vanishes hN
    (fun x _ ↦ hd x) h_valuation_norm
  funext τ
  simpa [F, smul_inv_smul] using congrFun hx ((Quotient.out x)⁻¹ • τ)

theorem modular_form_space_rank_bound {N : ℕ} (hN : 0 < N) (β : ℕ) :
    Module.rank ℂ (weakly_modular_form_space N β) ≤ (Gamma N).index * β + 1 := by
  classical
  set K := (Gamma N).index * β + 1 with hK
  have hmem : ∀ f : weakly_modular_form_space N β, ∃ c : ℕ → ℂ,
      hasSum_qexp_modular_form N β c fun τ ↦ (f : ℍ → ℂ) ((1 : SL(2, ℤ)) • τ) := fun f ↦ f.2.2 1
  choose c hc using hmem
  have hc' : ∀ f : weakly_modular_form_space N β, hasSum_qexp_modular_form N β (c f) f :=
    fun f ↦ by simpa using hc f
  let L : weakly_modular_form_space N β →ₗ[ℂ] (Fin K → ℂ) :=
    { toFun := fun f k ↦ c f k
      map_add' := fun f g ↦ by
        have h := q_expansion_coefficients_unique hN (hc' (f + g)) (d := c f + c g)
          (fun τ ↦ by simpa [mul_add, add_mul] using (hc' f τ).add (hc' g τ))
        funext k
        simp [h]
      map_smul' := fun a f ↦ by
        have h := q_expansion_coefficients_unique hN (hc' (a • f)) (d := fun n ↦ a * c f n) fun τ ↦ by
          convert (hc' f τ).mul_left a using 1
          · funext n
            simp only [Algebra.algebraMap_self, RingHom.id_apply]
            ring
          · simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
            ring
        funext k
        simp [h] }
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).mpr fun f hf ↦ Subtype.ext ?_
    refine vanishing_modular_form_dedekind_eta hN f.2 (hc' f) fun n hn ↦ ?_
    simpa [L] using congrFun hf ⟨n, by omega⟩
  calc Module.rank ℂ (weakly_modular_form_space N β) ≤ Module.rank ℂ (Fin K → ℂ) :=
        LinearMap.rank_le_of_injective L hinj
    _ = (Gamma N).index * β + 1 := by simp [hK]

end ModularForm
