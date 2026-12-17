module

public import Proofs.ramification_kahler_derivations

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open Finset

private def mv_polynomial_map_coeff_heights_valuations_kahler {M A B : Type} [CommSemiring A] [CommSemiring B] (F : A → B) (q : MvPolynomial M A) :
    MvPolynomial M B :=
  ∑ β ∈ q.support, MvPolynomial.monomial β (F (q.coeff β))

private lemma mv_polynomial_map_coeff_coeff {M A B : Type} [CommSemiring A] [CommSemiring B] {F : A → B} (hF : F 0 = 0)
    (q : MvPolynomial M A) (β : M →₀ ℕ) : (mv_polynomial_map_coeff_heights_valuations_kahler F q).coeff β = F (q.coeff β) := by
  classical
  rw [mv_polynomial_map_coeff_heights_valuations_kahler, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, hF]

private lemma mv_polynomial_X_pow_mul_coeff {M A : Type} [CommSemiring A] (q : MvPolynomial M A) (i : M) (e : ℕ)
    (β : M →₀ ℕ) : (MvPolynomial.X i ^ e * q).coeff β =
      if Finsupp.single i e ≤ β then q.coeff (β - Finsupp.single i e) else 0 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul', one_mul]

private lemma mv_polynomial_map_X_pow_mul_coeff {M A B : Type} [CommSemiring A] [CommSemiring B] {F : A → B}
    (hF : F 0 = 0) (q : MvPolynomial M A) (i : M) (e : ℕ) (β : M →₀ ℕ) :
    (MvPolynomial.X i ^ e * mv_polynomial_map_coeff_heights_valuations_kahler F q).coeff β = F ((MvPolynomial.X i ^ e * q).coeff β) := by
  rw [mv_polynomial_X_pow_mul_coeff, mv_polynomial_X_pow_mul_coeff]
  split_ifs
  · exact mv_polynomial_map_coeff_coeff hF _ _
  · exact hF.symm

section ramification_filtration
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : witt_polynomial_data k K} {ι : Type} [DecidableEq ι]
  {P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι)} {Y : ramification_data_heights_valuations_kahler P} (𝒪 : ramification_filtration Y)

private def has_power_series_at (q : 𝓑.witt_polynomial_data_index_type ⊕ ι) (f : Y.E) (s : PowerSeries P.L) : Prop :=
  ∃ h : f ∈ 𝒪.O (𝒪.pt q), 𝒪.eval_exponential_tensor q ⟨f, h⟩ = s

private def taylor_expansion (q : 𝓑.witt_polynomial_data_index_type ⊕ ι) (f : Y.E) : PowerSeries P.L := PowerSeries.mk fun t => 𝒪.coeff q t f

variable {𝒪} {q : 𝓑.witt_polynomial_data_index_type ⊕ ι} {f g : Y.E} {s u : PowerSeries P.L}

private lemma has_power_series_at_self (h : f ∈ 𝒪.O (𝒪.pt q)) : has_power_series_at 𝒪 q f (taylor_expansion 𝒪 q f) := by
  refine ⟨h, PowerSeries.ext fun t => ?_⟩
  simp [taylor_expansion, ramification_filtration.coeff, h]

private lemma has_power_series_at.mem_2 (h : has_power_series_at 𝒪 q f s) : f ∈ 𝒪.O (𝒪.pt q) := h.1

private lemma has_power_series_at.coeff (h : has_power_series_at 𝒪 q f s) (t : ℕ) : 𝒪.coeff q t f = PowerSeries.coeff t s := by
  obtain ⟨hf, rfl⟩ := h
  simp [ramification_filtration.coeff, hf]

private lemma has_power_series_at.unique_2 (h : has_power_series_at 𝒪 q f s) (h' : has_power_series_at 𝒪 q f u) : s = u := by
  obtain ⟨hf, rfl⟩ := h
  obtain ⟨hf', rfl⟩ := h'
  rfl

private lemma has_power_series_at.add (h : has_power_series_at 𝒪 q f s) (h' : has_power_series_at 𝒪 q g u) : has_power_series_at 𝒪 q (f + g) (s + u) := by
  obtain ⟨hf, rfl⟩ := h
  obtain ⟨hg, rfl⟩ := h'
  exact ⟨add_mem hf hg, by rw [← map_add]; rfl⟩

private lemma has_power_series_at.sub_2 (h : has_power_series_at 𝒪 q f s) (h' : has_power_series_at 𝒪 q g u) : has_power_series_at 𝒪 q (f - g) (s - u) := by
  obtain ⟨hf, rfl⟩ := h
  obtain ⟨hg, rfl⟩ := h'
  exact ⟨sub_mem hf hg, by rw [← map_sub]; rfl⟩

private lemma has_power_series_at.mul (h : has_power_series_at 𝒪 q f s) (h' : has_power_series_at 𝒪 q g u) : has_power_series_at 𝒪 q (f * g) (s * u) := by
  obtain ⟨hf, rfl⟩ := h
  obtain ⟨hg, rfl⟩ := h'
  exact ⟨mul_mem hf hg, by rw [← map_mul]; rfl⟩

private lemma has_power_series_at.smul (c : P.L) (h : has_power_series_at 𝒪 q f s) : has_power_series_at 𝒪 q (c • f) (c • s) := by
  obtain ⟨hf, rfl⟩ := h
  exact ⟨Subalgebra.smul_mem _ hf c, by rw [← map_smul]; rfl⟩

private lemma has_power_series_at.pow (h : has_power_series_at 𝒪 q f s) (n : ℕ) : has_power_series_at 𝒪 q (f ^ n) (s ^ n) := by
  obtain ⟨hf, rfl⟩ := h
  exact ⟨pow_mem hf n, by rw [← map_pow]; rfl⟩

private lemma has_power_series_at_algebra_map (c : P.L) : has_power_series_at 𝒪 q (algebraMap P.L Y.E c) (PowerSeries.C c) :=
  ⟨Subalgebra.algebraMap_mem _ c, by
    rw [show (⟨algebraMap P.L Y.E c, _⟩ : 𝒪.O (𝒪.pt q)) = algebraMap P.L _ c from rfl, AlgHom.commutes]; rfl⟩

private lemma relation_zero_zero_heights_valuations_kahler : has_power_series_at 𝒪 q 0 0 := by
  simpa using has_power_series_at_algebra_map (𝒪 := 𝒪) (q := q) 0

private lemma relation_finset_sum {A : Type} (S : Finset A) (F : A → Y.E) (G : A → PowerSeries P.L)
    (h : ∀ a ∈ S, has_power_series_at 𝒪 q (F a) (G a)) : has_power_series_at 𝒪 q (∑ a ∈ S, F a) (∑ a ∈ S, G a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using relation_zero_zero_heights_valuations_kahler
  | insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a S)).add (ih fun b hb => h b (mem_insert_of_mem hb))

private lemma relation_X : has_power_series_at 𝒪 q (Y.uniformizer_x q) PowerSeries.X := ⟨𝒪.y_in_ring_derivation_localization_and_maximal_ideal q, 𝒪.eval_exp_tensor q⟩

private lemma coeff_zero_is_zero_heights_valuations_kahler (t : ℕ) : 𝒪.coeff q t 0 = 0 := by
  rw [relation_zero_zero_heights_valuations_kahler.coeff, map_zero]

private lemma smul_coe_eq_coe_smul (c : ℚ) (y : Y.E) : c • y = (c : P.L) • y := by
  rw [Rat.smul_def, Algebra.smul_def, map_ratCast]

end ramification_filtration

private lemma sum_range_if_reindex {A : Type} [AddCommMonoid A] (G : ℕ → A) (k m n : ℕ) (hn : m < n) :
    ∑ j ∈ range n, (if k + 1 + j ≤ m then G (k + 1 + j) else 0) =
      ∑ a ∈ range (m + 1), if k + 1 ≤ a then G a else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have h1 : (range n).filter (fun j => k + 1 + j ≤ m) = range (m + 1 - (k + 1)) := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  have h2 : (range (m + 1)).filter (fun a => k + 1 ≤ a) = Ico (k + 1) (m + 1) := by
    ext a
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [h1, h2, Finset.sum_Ico_eq_sum_range]

private lemma coeff_sum_factorial_pow_mul {L : Type} [Field L] (T : ℕ → PowerSeries L) (m t : ℕ) :
    PowerSeries.coeff t (∑ a ∈ range (m + 1), ((a.factorial : L)⁻¹) • (PowerSeries.X ^ (m - a) * T a)) =
      ∑ a ∈ range (m + 1),
        (a.factorial : L)⁻¹ * if m - a ≤ t then PowerSeries.coeff (t - (m - a)) (T a) else 0 := by
  simp only [map_sum, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow_mul', smul_eq_mul]

private lemma coeff_mul_const_mvPoly {M L : Type} [CommSemiring L] (q : MvPolynomial M L) (a : L) (β : M →₀ ℕ) :
    (q * MvPolynomial.C a).coeff β = q.coeff β * a := by
  rw [mul_comm, MvPolynomial.coeff_C_mul, mul_comm]

private lemma coeff_mul_exp_X_coeff {M L : Type} [Field L] [CharZero L] (Φ : PowerSeries (MvPolynomial M L)) (i : M)
    (e m : ℕ) (β : M →₀ ℕ) : (PowerSeries.coeff m (Φ * exponential_monomial (MvPolynomial.X i) e)).coeff β =
      if e ≤ m then (e.factorial : L)⁻¹ * (MvPolynomial.X i ^ e * PowerSeries.coeff (m - e) Φ).coeff β else 0 := by
  rw [exponential_monomial, PowerSeries.monomial_eq_C_mul_X_pow, ← mul_assoc, mul_comm, PowerSeries.coeff_X_pow_mul']
  split_ifs
  · rw [PowerSeries.coeff_mul_C, mul_comm, smul_mul_assoc, MvPolynomial.coeff_smul, Rat.smul_def]
    push_cast
    rfl
  · simp

section Expansion
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : witt_polynomial_data k K} {ι M : Type} [DecidableEq ι]
  {P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι)} {Y : ramification_data_heights_valuations_kahler P} {𝒪 : ramification_filtration Y}

private lemma coeff_exp_linear_mul (ψ Ξ : PowerSeries (MvPolynomial M Y.E)) (i : M) (w : Y.E)
    (h : ψ = exponential_power_series_heights_valuations_kahler (MvPolynomial.X i * MvPolynomial.C w) * Ξ) (m : ℕ) (β : M →₀ ℕ) :
    (PowerSeries.coeff m ψ).coeff β = ∑ a ∈ range (m + 1),
      ((a.factorial : ℚ)⁻¹) • (w ^ a * (MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) Ξ).coeff β) := by
  rw [h, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [exponential_power_series_heights_valuations_kahler, PowerSeries.coeff_mk, smul_mul_assoc, MvPolynomial.coeff_smul, mul_pow, ← MvPolynomial.C_pow,
    mul_comm (MvPolynomial.X i ^ a), mul_assoc, MvPolynomial.coeff_C_mul]

private lemma relation_coeff_exp_inverse_mul (ψ Ξ : PowerSeries (MvPolynomial M Y.E)) (q : 𝓑.witt_polynomial_data_index_type ⊕ ι) (i : M)
    (h_stabilizer_3 : ∀ m β, (PowerSeries.coeff m Ξ).coeff β ∈ 𝒪.O (𝒪.pt q))
    (h : ψ = exponential_power_series_heights_valuations_kahler (MvPolynomial.X i * MvPolynomial.C (Y.uniformizer_x q)⁻¹) * Ξ) (m : ℕ) (β : M →₀ ℕ) :
    has_power_series_at 𝒪 q (Y.uniformizer_x q ^ m * (PowerSeries.coeff m ψ).coeff β)
      (∑ a ∈ range (m + 1), ((a.factorial : P.L)⁻¹) • (PowerSeries.X ^ (m - a) *
        taylor_expansion 𝒪 q ((MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) Ξ).coeff β))) := by
  rw [coeff_exp_linear_mul ψ Ξ i _ h, Finset.mul_sum]
  refine relation_finset_sum _ _ _ fun a ha => ?_
  have ha' : a ≤ m := Nat.lt_succ_iff.mp (mem_range.mp ha)
  have hmem : (MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) Ξ).coeff β ∈ 𝒪.O (𝒪.pt q) := by
    rw [mv_polynomial_X_pow_mul_coeff]
    split_ifs
    exacts [h_stabilizer_3 _ _, zero_mem _]
  have e : Y.uniformizer_x q ^ m * (((a.factorial : ℚ)⁻¹) • ((Y.uniformizer_x q)⁻¹ ^ a *
      (MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) Ξ).coeff β)) = ((a.factorial : P.L)⁻¹) •
        (Y.uniformizer_x q ^ (m - a) * (MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) Ξ).coeff β) := by
    rw [smul_coe_eq_coe_smul, mul_smul_comm, pow_sub₀ _ (𝒪.uniformizer_nonzero q) ha', inv_pow, mul_assoc]
    push_cast
    rfl
  rw [e]
  exact ((relation_X.pow _).mul (has_power_series_at_self hmem)).smul _

end Expansion

section cone_module_product_expansion
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : witt_polynomial_data k K} {ι : Type} [DecidableEq ι]
  {P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ ι)} {Y : ramification_data_heights_valuations_kahler P}

private def coeff_extract (𝒪 : ramification_filtration Y) (l : ι) (m n : ℕ) (f : Y.E) : P.L :=
  if n < m then 𝒪.coeff (.inr l) (m - 1 - n) (Y.uniformizer_x (.inr l) ^ m * f) else 0

open Classical in
private def decomposition_coefficient (𝒪 : ramification_filtration Y) (I : Finset ι) (m : ℕ) (f : Y.E) : P.L :=
  if h : f ≠ 0 ∧ ∃ c, f = algebraMap P.L Y.E c + ∑ l ∈ I, ∑ n ∈ range m, coeff_extract 𝒪 l m n f • Y.derivative_element l n
  then h.2.choose else 0

variable {𝒪 : ramification_filtration Y}

private lemma coeff_extract_zero (l : ι) (m n : ℕ) : coeff_extract 𝒪 l m n 0 = 0 := by
  simp [coeff_extract, coeff_zero_is_zero_heights_valuations_kahler]

private lemma decomposition_coefficient_zero (I : Finset ι) (m : ℕ) : decomposition_coefficient 𝒪 I m 0 = 0 := by
  simp [decomposition_coefficient]

private lemma decomposition_exists_witness (I : Finset ι) (m : ℕ) (f : Y.E)
    (h : ∃ c, f = algebraMap P.L Y.E c + ∑ l ∈ I, ∑ n ∈ range m, coeff_extract 𝒪 l m n f • Y.derivative_element l n) :
    f = algebraMap P.L Y.E (decomposition_coefficient 𝒪 I m f) +
      ∑ l ∈ I, ∑ n ∈ range m, coeff_extract 𝒪 l m n f • Y.derivative_element l n := by
  by_cases hf : f = 0
  · subst hf
    simp [decomposition_coefficient_zero, coeff_extract_zero]
  · rw [decomposition_coefficient, dif_pos ⟨hf, h⟩]
    exact h.choose_spec

end cone_module_product_expansion


theorem implication_chain_to_solution_triple : implication_chain_to_heights_valuations_kahler_4 := by
  intro h_closed_ball_prop h_matrix_action k K _ _ _ _ 𝓑 ι M _ _ P Y 𝒪 p
  classical
  obtain ⟨hoff, hq, hx⟩ := h_matrix_action k K 𝓑 ι M P Y 𝒪 p
  obtain ⟨hrp, -, -, h_deformation⟩ := h_closed_ball_prop k K 𝓑 ι P Y 𝒪
  choose Ξ choose_witness_2 h_stabilizer_3 using hx
  have hS : ∀ i m β, has_power_series_at 𝒪 (.inr (p i)) (Y.uniformizer_x (.inr (p i)) ^ m * (PowerSeries.coeff m (Y.ramification_power_series p)).coeff β)
      (∑ a ∈ range (m + 1), ((a.factorial : P.L)⁻¹) • (PowerSeries.X ^ (m - a) *
        taylor_expansion 𝒪 (.inr (p i)) ((MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) (Ξ i)).coeff β))) :=
    fun i m β => relation_coeff_exp_inverse_mul _ _ _ i (choose_witness_2 i) (h_stabilizer_3 i) m β
  have exp_nilpotent_intertiner : ∀ m β, (PowerSeries.coeff m (Y.ramification_power_series p)).coeff β =
      algebraMap P.L Y.E (decomposition_coefficient 𝒪 (univ.map p) m ((PowerSeries.coeff m (Y.ramification_power_series p)).coeff β)) +
        ∑ l, ∑ n ∈ range m, coeff_extract 𝒪 (p l) m n ((PowerSeries.coeff m (Y.ramification_power_series p)).coeff β) •
          Y.derivative_element (p l) n := by
    intro m β
    have := decomposition_exists_witness (𝒪 := 𝒪) (univ.map p) m ((PowerSeries.coeff m (Y.ramification_power_series p)).coeff β) ?_
    · rwa [sum_map] at this
    obtain ⟨c, hc⟩ := h_deformation (univ.map p) m _
      (fun v boolean_component_weight => hoff m β v (fun j h => boolean_component_weight ⟨_, h.symm⟩) (fun i h => boolean_component_weight ⟨_, h.symm⟩)) (hq m β)
      (fun i hi => hoff m β _ (fun j h => by simpa using 𝒪.pt.injective h)
        (fun i' h => hi (by rw [Sum.inr.inj (𝒪.pt.injective h)]; exact mem_map_of_mem _ (mem_univ _))))
      (fun i hi => by obtain ⟨i', -, rfl⟩ := mem_map.mp hi; exact (hS i' m β).mem_2)
    refine ⟨c, hc.trans ?_⟩
    congr 1
    refine sum_congr rfl fun l _ => sum_congr rfl fun n hn => ?_
    simp [coeff_extract, mem_range.mp hn]
  obtain ⟨κ, hκ⟩ : ∃ κ : PowerSeries (MvPolynomial M P.L), ∀ m β, (PowerSeries.coeff m κ).coeff β =
      decomposition_coefficient 𝒪 (univ.map p) m ((PowerSeries.coeff m (Y.ramification_power_series p)).coeff β) :=
    ⟨PowerSeries.mk fun m => mv_polynomial_map_coeff_heights_valuations_kahler (decomposition_coefficient 𝒪 (univ.map p) m) (PowerSeries.coeff m (Y.ramification_power_series p)),
      fun m β => by rw [PowerSeries.coeff_mk, mv_polynomial_map_coeff_coeff (decomposition_coefficient_zero _ _)]⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : M → ℕ → PowerSeries (MvPolynomial M P.L), ∀ l n m β,
      (PowerSeries.coeff m (γ l n)).coeff β = coeff_extract 𝒪 (p l) m n ((PowerSeries.coeff m (Y.ramification_power_series p)).coeff β) :=
    ⟨fun l n => PowerSeries.mk fun m => mv_polynomial_map_coeff_heights_valuations_kahler (coeff_extract 𝒪 (p l) m n) (PowerSeries.coeff m (Y.ramification_power_series p)),
      fun l n m β => by rw [PowerSeries.coeff_mk, mv_polynomial_map_coeff_coeff (coeff_extract_zero _ _ _)]⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : M → ℕ → PowerSeries (MvPolynomial M P.L), ∀ i j m e β,
      (MvPolynomial.X i ^ e * PowerSeries.coeff m (χ i j)).coeff β =
        𝒪.coeff (.inr (p i)) j ((MvPolynomial.X i ^ e * PowerSeries.coeff m (Ξ i)).coeff β) :=
    ⟨fun i j => PowerSeries.mk fun m => mv_polynomial_map_coeff_heights_valuations_kahler (𝒪.coeff (.inr (p i)) j) (PowerSeries.coeff m (Ξ i)),
      fun i j m e β => by rw [PowerSeries.coeff_mk, mv_polynomial_map_X_pow_mul_coeff (coeff_zero_is_zero_heights_valuations_kahler _)]⟩
  refine ⟨κ, γ, χ, ⟨fun l n => ?_, fun m β => ?_⟩, ⟨?_, fun n i k => ?_, fun n i j => ?_⟩⟩
  · rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    ext β
    rw [hγ, coeff_extract, if_neg (by omega)]
    simp
  · simp only [hκ, hγ]
    exact exp_nilpotent_intertiner m β
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have h0 : PowerSeries.coeff 0 (Y.ramification_power_series p) = 1 := by simp [ramification_data_heights_valuations_kahler.ramification_power_series, twisted_gl_map]
    have hc : decomposition_coefficient 𝒪 (univ.map p) 0 1 = 1 := by
      have h1 := decomposition_exists_witness (𝒪 := 𝒪) (univ.map p) 0 1 ⟨1, by simp⟩
      simp only [range_zero, sum_empty, sum_const_zero, add_zero] at h1
      exact (algebraMap P.L Y.E).injective (by rw [← h1, map_one])
    ext β
    rw [hκ, h0, MvPolynomial.coeff_one, MvPolynomial.coeff_one]
    split_ifs
    · exact hc
    · exact decomposition_coefficient_zero _ _
  · rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [map_sub, sub_eq_zero]
    ext β
    rw [hγ, map_sum, MvPolynomial.coeff_sum]
    simp only [coeff_mul_exp_X_coeff, hχ]
    refine Eq.trans ?_ ((sum_range_if_reindex (fun a => ((a.factorial : P.L)⁻¹) * 𝒪.coeff (.inr (p i)) (a - (k + 1))
      ((MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) (Ξ i)).coeff β)) k m n hm).symm.trans
        (sum_congr rfl fun j _ => by simp only [Nat.add_sub_cancel_left]))
    unfold coeff_extract
    split_ifs with final_assembly_result
    · rw [(hS i m β).coeff, coeff_sum_factorial_pow_mul]
      refine sum_congr rfl fun a ha => ?_
      have ha' := mem_range.mp ha
      split_ifs with h1 h2 h2
      · rw [taylor_expansion, PowerSeries.coeff_mk, show m - 1 - k - (m - a) = a - (k + 1) by omega]
      · omega
      · omega
      · simp
    · exact (sum_eq_zero fun a ha => if_neg (by have := mem_range.mp ha; omega)).symm
  · rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [map_sub, sub_eq_zero]
    ext β
    have coeff_eq_x : ((PowerSeries.coeff m) (if j = 0 then κ else 0)).coeff β =
        if j = 0 then decomposition_coefficient 𝒪 (univ.map p) m ((PowerSeries.coeff m (Y.ramification_power_series p)).coeff β) else 0 := by
      split_ifs
      · exact hκ m β
      · simp
    rw [map_add, MvPolynomial.coeff_add, coeff_eq_x, map_sum, MvPolynomial.coeff_sum, map_sum, MvPolynomial.coeff_sum]
    simp only [map_sum, MvPolynomial.coeff_sum, PowerSeries.coeff_mul_C, coeff_mul_const_mvPoly, hγ, coeff_mul_exp_X_coeff, hχ]
    set f := (PowerSeries.coeff m (Y.ramification_power_series p)).coeff β with hf_def
    set c := decomposition_coefficient 𝒪 (univ.map p) m f with h_c_def_4
    set z := Y.uniformizer_x (.inr (p i)) with z_def
    have hG : ∀ l k, k ∉ range m → coeff_extract 𝒪 (p l) m k f = 0 := fun l k hk => by
      rw [coeff_extract, if_neg (by simpa using hk)]
    have hsub : range m ⊆ range n := fun x hx => mem_range.2 (lt_of_lt_of_le (mem_range.1 hx) hm.le)
    have hsum : ∀ l, ∑ k ∈ range n, coeff_extract 𝒪 (p l) m k f * 𝒪.coeff (.inr (p i)) j
        (Y.corrected_derivative (p l) k (p i)) = ∑ k ∈ range m, coeff_extract 𝒪 (p l) m k f * 𝒪.coeff (.inr (p i)) j
          (Y.corrected_derivative (p l) k (p i)) := fun l =>
      (sum_subset hsub fun k _ hk => by rw [hG l k hk, zero_mul]).symm
    simp only [hsum]
    rw [← sum_filter, show (range n).filter (fun e => e ≤ m) = range (m + 1) by
      ext e; simp only [mem_filter, mem_range]; omega]
    have hg := (has_power_series_at_algebra_map (𝒪 := 𝒪) (q := .inr (p i)) c).add (relation_finset_sum univ
      (fun l => ∑ k ∈ range m, coeff_extract 𝒪 (p l) m k f • Y.corrected_derivative (p l) k (p i)) _
      fun l _ => relation_finset_sum _ _ _ fun k _ => (has_power_series_at_self (hrp _ _ _)).smul (coeff_extract 𝒪 (p l) m k f))
    have hgf : algebraMap P.L Y.E c + ∑ l, ∑ k ∈ range m, coeff_extract 𝒪 (p l) m k f •
        Y.corrected_derivative (p l) k (p i) = f - ∑ k ∈ range m, coeff_extract 𝒪 (p i) m k f • z⁻¹ ^ (k + 1) := by
      have hf := exp_nilpotent_intertiner m β
      rw [← hf_def] at hf
      simp only [ramification_data_heights_valuations_kahler.corrected_derivative, smul_sub, sum_sub_distrib, smul_ite, smul_zero, p.injective.eq_iff]
      simp only [Finset.sum_ite_irrel, sum_const_zero, Finset.sum_ite_eq', mem_univ, ite_true, ← z_def]
      linear_combination -hf
    have h_z_pow_mem : has_power_series_at 𝒪 (.inr (p i)) (z ^ m * (f - ∑ k ∈ range m, coeff_extract 𝒪 (p i) m k f • z⁻¹ ^ (k + 1)))
        ((∑ a ∈ range (m + 1), ((a.factorial : P.L)⁻¹) • (PowerSeries.X ^ (m - a) *
          taylor_expansion 𝒪 (.inr (p i)) ((MvPolynomial.X i ^ a * PowerSeries.coeff (m - a) (Ξ i)).coeff β))) -
          ∑ k ∈ range m, coeff_extract 𝒪 (p i) m k f • PowerSeries.X ^ (m - 1 - k)) := by
      have e : z ^ m * (f - ∑ k ∈ range m, coeff_extract 𝒪 (p i) m k f • z⁻¹ ^ (k + 1)) =
          z ^ m * f - ∑ k ∈ range m, coeff_extract 𝒪 (p i) m k f • z ^ (m - 1 - k) := by
        rw [mul_sub, mul_sum]
        congr 1
        refine sum_congr rfl fun k hk => ?_
        have hk' := mem_range.mp hk
        rw [mul_smul_comm, inv_pow, ← pow_sub₀ _ (𝒪.uniformizer_nonzero _) (by omega : k + 1 ≤ m),
          show m - (k + 1) = m - 1 - k by omega]
      rw [e]
      exact (hS i m β).sub_2 (relation_finset_sum _ _ _ fun k _ => (relation_X.pow _).smul _)
    rw [← hgf] at h_z_pow_mem
    have key := congrArg (PowerSeries.coeff (j + m)) (((relation_X.pow m).mul hg).unique_2 h_z_pow_mem)
    have norm_nonneg_z : PowerSeries.coeff (j + m) (∑ k ∈ range m, coeff_extract 𝒪 (p i) m k f •
        (PowerSeries.X : PowerSeries P.L) ^ (m - 1 - k)) = 0 := by
      rw [map_sum]
      exact sum_eq_zero fun k hk => by
        rw [PowerSeries.coeff_smul, PowerSeries.coeff_X_pow, if_neg (by have := mem_range.mp hk; omega), smul_zero]
    rw [PowerSeries.coeff_X_pow_mul, map_sub, norm_nonneg_z, sub_zero, coeff_sum_factorial_pow_mul, map_add, PowerSeries.coeff_C] at key
    simp only [map_sum, PowerSeries.coeff_smul, taylor_expansion, PowerSeries.coeff_mk, smul_eq_mul] at key
    rw [key]
    refine sum_congr rfl fun a ha => ?_
    have ha' := mem_range.mp ha
    rw [if_pos (by omega), show j + m - (m - a) = j + a by omega]

end valuation_height_bounds_4.heights_valuations_kahler
