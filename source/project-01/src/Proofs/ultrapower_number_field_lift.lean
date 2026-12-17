import Proofs.finite_place_norm_bounds
import Proofs.valuation_approximation_2

namespace E291425
open MvPolynomial NumberField Height Filter
noncomputable section

structure ultrafilter_limit_homomorphism (U : Ultrafilter ℕ) (Φ : Type) [Field Φ] [Algebra dual_algebraic_closure_Q Φ] where
  val : ℕ → Φ → dual_algebraic_closure_Q
  add : ∀ a b, ∀ᶠ n in U, val n (a + b) = val n a + val n b
  mul : ∀ a b, ∀ᶠ n in U, val n (a * b) = val n a * val n b
  const : ∀ c, ∀ᶠ n in U, val n (algebraMap dual_algebraic_closure_Q Φ c) = c
  field : ∀ G : Finset Φ, ∃ K : Subfield dual_algebraic_closure_Q, NumberField K ∧ ∀ u ∈ G, ∀ᶠ n in U, val n u ∈ K

open Classical in
def alg_indep_elim (K : Subfield dual_algebraic_closure_Q) (c : dual_algebraic_closure_Q) : K := if h : c ∈ K then ⟨c, h⟩ else 0

theorem subfield_elem_or_zero_coe {K : Subfield dual_algebraic_closure_Q} {c : dual_algebraic_closure_Q} (h : c ∈ K) : (alg_indep_elim K c : dual_algebraic_closure_Q) = c := by simp [alg_indep_elim, h]
@[simp] theorem subfield_elem_or_zero_id {K : Subfield dual_algebraic_closure_Q} (c : K) : alg_indep_elim K c = c := by simp [alg_indep_elim]
theorem subgroup_eigenvalue_algebraicity (s : Finset dual_algebraic_closure_Q) : ∃ K : Subfield dual_algebraic_closure_Q, NumberField K ∧ ∀ c ∈ s, c ∈ K := by
  have : Algebra.IsAlgebraic ℚ dual_algebraic_closure_Q := AlgebraicClosure.isAlgebraic ℚ
  have h : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (s : Set dual_algebraic_closure_Q)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  exact ⟨(IntermediateField.adjoin ℚ (s : Set dual_algebraic_closure_Q)).toSubfield, { to_finiteDimensional := h },
    fun c hc => IntermediateField.subset_adjoin ℚ (s : Set dual_algebraic_closure_Q) hc⟩
theorem number_field_sup_is_number_field (K K' : Subfield dual_algebraic_closure_Q) [NumberField K] [NumberField K'] : NumberField ↥(K ⊔ K') := by
  let E : IntermediateField ℚ dual_algebraic_closure_Q := K.toIntermediateField fun q => SubfieldClass.ratCast_mem K q
  let E' : IntermediateField ℚ dual_algebraic_closure_Q := K'.toIntermediateField fun q => SubfieldClass.ratCast_mem K' q
  have h1 : FiniteDimensional ℚ E := NumberField.to_finiteDimensional (K := K)
  have h2 : FiniteDimensional ℚ E' := NumberField.to_finiteDimensional (K := K')
  have h : FiniteDimensional ℚ ↥(E ⊔ E') := IntermediateField.finiteDimensional_sup E E'
  have e : (E ⊔ E').toSubfield = K ⊔ K' := IntermediateField.sup_toSubfield E E'
  rw [← e]
  exact { to_finiteDimensional := h }
theorem gen_sub_iterate {σ : Type} (K : Subfield dual_algebraic_closure_Q) (A : MvPolynomial σ dual_algebraic_closure_Q) (h : ∀ α, A.coeff α ∈ K) :
    ∃ A' : MvPolynomial σ K, map K.subtype A' = A ∧ ∀ m, A.IsHomogeneous m → A'.IsHomogeneous m := by
  obtain ⟨A', hA'⟩ : ∃ A' : MvPolynomial σ K, map K.subtype A' = A := by
    refine ⟨∑ α ∈ A.support, monomial α (alg_indep_elim K (A.coeff α)), ?_⟩
    rw [map_sum]
    conv_rhs => rw [A.as_sum]
    exact Finset.sum_congr rfl fun α _ => by rw [map_monomial, Subfield.coe_subtype, subfield_elem_or_zero_coe (h α)]
  refine ⟨A', hA', fun m hm d hd => hm ?_⟩
  rw [← hA', coeff_map]
  exact (map_ne_zero K.subtype).2 hd

abbrev germ_of_type (U : Ultrafilter ℕ) : Type := Germ (U : Filter ℕ) dual_algebraic_closure_Q

instance ultrapower_algebra_instance (U : Ultrafilter ℕ) : Algebra dual_algebraic_closure_Q (germ_of_type U) where
  algebraMap := (Germ.coeRingHom (U : Filter ℕ)).comp (Pi.constRingHom ℕ dual_algebraic_closure_Q)
  commutes' _ _ := mul_comm _ _
  smul_def' _ x := Germ.inductionOn x fun _ => rfl

theorem aeval_eq_germ_eval (U : Ultrafilter ℕ) {ι : Type} (w : ℕ → ι → dual_algebraic_closure_Q) (A : MvPolynomial ι dual_algebraic_closure_Q) :
    aeval (fun i => ((fun n => w n i : ℕ → dual_algebraic_closure_Q) : germ_of_type U)) A = ((fun n => eval (w n) A : ℕ → dual_algebraic_closure_Q) : germ_of_type U) := by
  induction A using MvPolynomial.induction_on with
  | C c => simp only [aeval_C, eval_C]; rfl
  | add p q hp hq => simp only [map_add, hp, hq]; rfl
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_X]; rfl

theorem eval_homogeneous_scaling_derivation_conductor_valuation {ι : Type} {A : MvPolynomial ι dual_algebraic_closure_Q} {m : ℕ} (h : A.IsHomogeneous m) (c : dual_algebraic_closure_Q)
    (y : ι → dual_algebraic_closure_Q) : eval (fun i => c * y i) A = c ^ m * eval y A := aeval_smul_homogeneous_valuation_ring_hom_properties_8 h c y

theorem adjoin_range_eq_top_of_le {L κ : Type} [Field L] [Algebra dual_algebraic_closure_Q L] {F : IntermediateField dual_algebraic_closure_Q L} (y : κ → F)
    (h : F ≤ IntermediateField.adjoin dual_algebraic_closure_Q (Set.range fun i => (y i : L))) :
    IntermediateField.adjoin dual_algebraic_closure_Q (Set.range y) = ⊤ := by
  refine eq_top_iff.2 fun u _ => ?_
  have e := IntermediateField.adjoin_map dual_algebraic_closure_Q (Set.range y) F.val
  rw [← Set.range_comp] at e
  obtain ⟨v, ratio_le_sum_cross, e2⟩ := (e.ge (h u.2) : (u : L) ∈ (IntermediateField.adjoin dual_algebraic_closure_Q (Set.range y)).map F.val)
  exact (Subtype.ext e2 : v = u) ▸ ratio_le_sum_cross

namespace ultrafilter_limit_homomorphism
variable {U : Ultrafilter ℕ} {Φ : Type} [Field Φ] [Algebra dual_algebraic_closure_Q Φ] (σ : ultrafilter_limit_homomorphism U Φ)

theorem val_phi_one : ∀ᶠ n in U, σ.val n 1 = 1 := by simpa using σ.const 1
theorem val_zero_eq_zero_cost_monotonicity_and_valuation_properties : ∀ᶠ n in U, σ.val n 0 = 0 := by simpa using σ.const 0

def ring_hom_to_ultrapower : Φ →ₐ[dual_algebraic_closure_Q] germ_of_type U where
  toFun u := ((fun n => σ.val n u : ℕ → dual_algebraic_closure_Q) : germ_of_type U)
  map_one' := Germ.coe_eq.2 σ.val_phi_one
  map_mul' a b := Germ.coe_eq.2 (σ.mul a b)
  map_zero' := Germ.coe_eq.2 σ.val_zero_eq_zero_cost_monotonicity_and_valuation_properties
  map_add' a b := Germ.coe_eq.2 (σ.add a b)
  commutes' c := Germ.coe_eq.2 (σ.const c)

theorem val_neg_on_sub (a : Φ) : ∀ᶠ n in U, σ.val n (-a) = -σ.val n a := Germ.coe_eq.1 (map_neg σ.ring_hom_to_ultrapower a)
theorem val_inverse (a : Φ) : ∀ᶠ n in U, σ.val n a⁻¹ = (σ.val n a)⁻¹ := Germ.coe_eq.1 (map_inv₀ σ.ring_hom_to_ultrapower a)
theorem val_map_pow (a : Φ) (i : ℕ) : ∀ᶠ n in U, σ.val n (a ^ i) = σ.val n a ^ i :=
  Germ.coe_eq.1 (map_pow σ.ring_hom_to_ultrapower a i)
theorem val_phi_finset_sum {ι : Type} (s : Finset ι) (a : ι → Φ) :
    ∀ᶠ n in U, σ.val n (∑ i ∈ s, a i) = ∑ i ∈ s, σ.val n (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using σ.val_zero_eq_zero_cost_monotonicity_and_valuation_properties
  | insert i s hi ih =>
    filter_upwards [ih, σ.add (a i) (∑ i ∈ s, a i)] with n h1 h2
    rw [Finset.sum_insert hi, Finset.sum_insert hi, h2, h1]
theorem val_aeval_eq_eval (t : Φ) (p : Polynomial dual_algebraic_closure_Q) :
    ∀ᶠ n in U, σ.val n (Polynomial.aeval t p) = p.eval (σ.val n t) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    filter_upwards [hp, hq, σ.add (Polynomial.aeval t p) (Polynomial.aeval t q)] with n h1 h2 h3
    rw [map_add, h3, h1, h2, Polynomial.eval_add]
  | monomial i c =>
    filter_upwards [σ.mul (algebraMap dual_algebraic_closure_Q Φ c) (t ^ i), σ.const c, σ.val_map_pow t i] with n h1 h2 h3
    rw [Polynomial.aeval_monomial, h1, h2, h3, Polynomial.eval_monomial]

def subfield_of_limit (K : Subfield dual_algebraic_closure_Q) : Subfield Φ where
  carrier := {u | ∀ᶠ n in U, σ.val n u ∈ K}
  mul_mem' {a b} ha hb := by
    filter_upwards [ha, hb, σ.mul a b] with n h1 h2 h3 using h3 ▸ mul_mem h1 h2
  one_mem' := σ.val_phi_one.mono fun n h => h ▸ one_mem K
  add_mem' {a b} ha hb := by
    filter_upwards [ha, hb, σ.add a b] with n h1 h2 h3 using h3 ▸ add_mem h1 h2
  zero_mem' := σ.val_zero_eq_zero_cost_monotonicity_and_valuation_properties.mono fun n h => h ▸ zero_mem K
  neg_mem' {a} ha := by
    filter_upwards [ha, σ.val_neg_on_sub a] with n h1 h2 using h2 ▸ neg_mem h1
  inv_mem' a ha := by
    filter_upwards [ha, σ.val_inverse a] with n h1 h2 using h2 ▸ inv_mem h1

def approx_of_leq_R (K : Subfield dual_algebraic_closure_Q) (n : ℕ) (u : Φ) : K := alg_indep_elim K (σ.val n u)

def proportional_to_val {ι : Type} (y : ι → Φ) (z : ℕ → ι → dual_algebraic_closure_Q) : Prop :=
  ∀ᶠ n in U, ∃ c : dual_algebraic_closure_Q, c ≠ 0 ∧ ∀ i, z n i = c * σ.val n (y i)

theorem algebraMap_mem_subfield_of_limit_iff {K : Subfield dual_algebraic_closure_Q} {c : dual_algebraic_closure_Q} : algebraMap dual_algebraic_closure_Q Φ c ∈ σ.subfield_of_limit K ↔ c ∈ K := by
  refine ⟨fun h => ?_, fun h => (σ.const c).mono fun n e => by rw [e]; exact h⟩
  obtain ⟨n, h1, h2⟩ := (Eventually.and h (σ.const c)).exists
  exact h2 ▸ h1
theorem nonzero_val_eventually {u : Φ} (hu : u ≠ 0) : ∀ᶠ n in U, σ.val n u ≠ 0 :=
  Ultrafilter.eventually_not.2 fun h => (map_ne_zero σ.ring_hom_to_ultrapower).2 hu (Germ.coe_eq.2 h)
theorem val_phi_aeval {ι : Type} (y : ι → Φ) (A : MvPolynomial ι dual_algebraic_closure_Q) :
    ∀ᶠ n in U, σ.val n (aeval y A) = eval (fun i => σ.val n (y i)) A :=
  Germ.coe_eq.1 ((comp_aeval_apply y σ.ring_hom_to_ultrapower A).trans (aeval_eq_germ_eval U (fun n i => σ.val n (y i)) A))
theorem kernel_eval_hom {ι : Type} [Finite ι] (y : ι → Φ) :
    ∀ᶠ n in U, ∀ A : MvPolynomial ι dual_algebraic_closure_Q, aeval y A = 0 → eval (fun i => σ.val n (y i)) A = 0 := by
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (RingHom.ker (aeval y : MvPolynomial ι dual_algebraic_closure_Q →ₐ[dual_algebraic_closure_Q] Φ))
  filter_upwards [(eventually_all_finset s).2 fun A _ => σ.val_phi_aeval y A, σ.val_zero_eq_zero_cost_monotonicity_and_valuation_properties] with n h1 h2 A hA
  refine (Submodule.span_le (p := RingHom.ker (eval fun i => σ.val n (y i)))).2 (fun B hB => ?_) (hs.ge hA)
  have h3 : aeval y B = 0 := hs.le (Submodule.subset_span hB)
  have h4 := h1 B hB
  rw [h3, h2] at h4
  exact h4.symm
theorem limit_subfield_eval_map {K : Subfield dual_algebraic_closure_Q} {ι : Type} (y : ι → Φ) (hy : ∀ i, y i ∈ σ.subfield_of_limit K) (A : MvPolynomial ι K) :
    ∀ᶠ n in U, σ.approx_of_leq_R K n (aeval y (map K.subtype A)) = eval (fun i => σ.approx_of_leq_R K n (y i)) A := by
  have key : ∀ᶠ n in U, eval (fun i => σ.val n (y i)) (map K.subtype A) =
      K.subtype (eval (fun i => σ.approx_of_leq_R K n (y i)) A) := by
    induction A using MvPolynomial.induction_on with
    | C c => exact Eventually.of_forall fun n => by simp
    | add p q hp hq =>
      filter_upwards [hp, hq] with n h1 h2
      simp only [map_add, h1, h2]
    | mul_X p i hp =>
      filter_upwards [hp, hy i] with n h1 h2
      simp only [map_mul, h1, map_X, eval_X]
      rw [Subfield.coe_subtype, approx_of_leq_R, subfield_elem_or_zero_coe h2]
  filter_upwards [key, σ.val_phi_aeval y (map K.subtype A)] with n h1 h2
  rw [approx_of_leq_R, h2, h1]
  exact subfield_elem_or_zero_id _
theorem limit_subfield_aeval_int {K : Subfield dual_algebraic_closure_Q} {ι : Type} (y : ι → Φ) (hy : ∀ i, y i ∈ σ.subfield_of_limit K) (A : MvPolynomial ι ℤ) :
    ∀ᶠ n in U, σ.approx_of_leq_R K n (aeval y A) = aeval (fun i => σ.approx_of_leq_R K n (y i)) A := by
  have h := σ.limit_subfield_eval_map y hy (map (algebraMap ℤ K) A)
  rw [MvPolynomial.map_map, RingHom.ext_int (K.subtype.comp (algebraMap ℤ K)) (algebraMap ℤ dual_algebraic_closure_Q), aeval_map_algebraMap] at h
  exact h.mono fun n e => by rw [e, eval_map, aeval_def]
theorem limit_subfield_eval_map_repeat {K : Subfield dual_algebraic_closure_Q} {ι : Type} (y : ι → Φ) (hy : ∀ i, y i ∈ σ.subfield_of_limit K) (A : MvPolynomial ι K) :
    ∀ᶠ n in U, σ.approx_of_leq_R K n (aeval y (map K.subtype A)) = eval (fun i => σ.approx_of_leq_R K n (y i)) A := σ.limit_subfield_eval_map y hy A
theorem proportional_to_val.homogeneous_aeval_zero_iff_eval_zero {σ : ultrafilter_limit_homomorphism U Φ} {ι : Type} {y : ι → Φ} {z : ℕ → ι → dual_algebraic_closure_Q} (h : σ.proportional_to_val y z)
    {A : MvPolynomial ι dual_algebraic_closure_Q} {r : ℕ} (hA : A.IsHomogeneous r) : aeval y A = 0 ↔ ∀ᶠ n in U, eval (z n) A = 0 := by
  have key : ∀ᶠ n in U, (eval (z n) A = 0 ↔ σ.val n (aeval y A) = 0) := by
    filter_upwards [h, σ.val_phi_aeval y A] with n ⟨c, hc, e⟩ h2
    rw [show z n = fun i => c * σ.val n (y i) from funext e, eval_homogeneous_scaling_derivation_conductor_valuation hA, h2, mul_eq_zero,
      or_iff_right (pow_ne_zero _ hc)]
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · rw [h0] at key
    filter_upwards [key, σ.val_zero_eq_zero_cost_monotonicity_and_valuation_properties] with n h1 h2 using h1.2 h2
  · by_contra kernel_nonzero
    obtain ⟨n, h1, h2, h3⟩ := (key.and (h0.and (σ.nonzero_val_eventually kernel_nonzero))).exists
    exact h3 (h1.1 h2)
theorem transcendental_log_height_tends_to_infinity {t : Φ} (ht : Transcendental dual_algebraic_closure_Q t) (K : Subfield dual_algebraic_closure_Q) [NumberField K] (hK : t ∈ σ.subfield_of_limit K) :
    Tendsto (fun n => logHeight₁ (σ.approx_of_leq_R K n t)) U atTop := by
  refine tendsto_atTop.2 fun B => ?_
  have hfin : {x : K | logHeight₁ x ≤ B}.Finite := Northcott.finite_le B
  have h1 : ∀ c : K, ∀ᶠ n in U, σ.approx_of_leq_R K n t ≠ c := fun c => by
    have h0 : t + -algebraMap dual_algebraic_closure_Q Φ c ≠ 0 := fun e =>
      ht (by rw [add_neg_eq_zero.1 e]; exact isAlgebraic_algebraMap _)
    filter_upwards [hK, σ.nonzero_val_eventually h0, σ.add t (-algebraMap dual_algebraic_closure_Q Φ c), σ.val_neg_on_sub (algebraMap dual_algebraic_closure_Q Φ c),
      σ.const c] with n a1 a2 a3 a_le_t_minus_invR_times_J_with_Q iterated_double_bound_ackermann_five e
    rw [a3, a_le_t_minus_invR_times_J_with_Q, iterated_double_bound_ackermann_five, ← e, approx_of_leq_R, subfield_elem_or_zero_coe a1, add_neg_cancel] at a2
    exact a2 rfl
  filter_upwards [(eventually_all_finite hfin).2 fun c _ => h1 c] with n hn
  by_contra hlt
  exact hn _ (not_le.1 hlt).le rfl
theorem admissible_D_bound [transcendental_extension_class_derivation_conductor_valuation dual_algebraic_closure_Q Φ] {t : Φ} (ht : Transcendental dual_algebraic_closure_Q t) (u : Φ) : ∃ (c : ℝ) (G : Finset Φ),
    ∀ (K : Subfield dual_algebraic_closure_Q) [NumberField K], (∀ g ∈ G, g ∈ σ.subfield_of_limit K) →
      ∀ᶠ n in U, logHeight₁ (σ.approx_of_leq_R K n u) ≤ c * logHeight₁ (σ.approx_of_leq_R K n t) := by
  classical
  have := transcendental_extension_finite_dimensional ht
  obtain ⟨g, hg, hgu⟩ : IsAlgebraic (Algebra.adjoin dual_algebraic_closure_Q {t}) u :=
    IntermediateField.isAlgebraic_adjoin_iff.1 (IsAlgebraic.of_finite _ u)
  have hex : ∀ i : Fin (g.natDegree + 1), ∃ p : Polynomial dual_algebraic_closure_Q, Polynomial.aeval t p = (g.coeff i : Φ) :=
    fun i => (Algebra.adjoin_singleton_eq_range_aeval dual_algebraic_closure_Q t).le (g.coeff i).2
  choose p hp using hex
  have hrel : ∑ i, Polynomial.aeval t (p i) * u ^ (i : ℕ) = 0 := by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range] at hgu
    rw [← hgu]
    exact Finset.sum_congr rfl fun i _ => by rw [hp]; rfl
  have hlast : Polynomial.aeval t (p (Fin.last _)) ≠ 0 := by
    rw [hp]
    exact fun e => Polynomial.leadingCoeff_ne_zero.2 hg (Subtype.ext e)
  generalize g.natDegree = d at p hrel hlast
  refine ⟨∑ i, (((p i).natDegree : ℝ) + (p (Fin.last d)).natDegree) + 1, insert t (insert u
    ((Finset.univ.biUnion fun i => (p i).coeffs).image (algebraMap dual_algebraic_closure_Q Φ))), fun K _ hG => ?_⟩
  have weighted_sum_bound_sieve_approximation_implications := hG t (Finset.mem_insert_self _ _)
  have apply_hg_mem := hG u (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hex : ∀ i, ∃ q : Polynomial K, q.map K.subtype = p i := fun i => by
    refine (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts _).2 fun j => ?_)
    by_cases h0 : (p i).coeff j = 0
    · exact ⟨0, by rw [h0, map_zero]⟩
    · exact ⟨⟨_, σ.algebraMap_mem_subfield_of_limit_iff.1 (hG _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_biUnion.2
          ⟨i, Finset.mem_univ _, Polynomial.coeff_mem_coeffs h0⟩)))))⟩, rfl⟩
  choose q hq using hex
  have total_coeff_degree : ∀ i, (q i).natDegree = (p i).natDegree := fun i => by
    rw [← hq i, Polynomial.natDegree_map]
  choose C hC using fun i => log_height_aeval_bound_log_height_main_inequality (q i)
  obtain ⟨C0, valuation_compat_3⟩ := root_height_bound_derivation_conductor_valuation_2 (K := K) (n := d)
  filter_upwards [weighted_sum_bound_sieve_approximation_implications, apply_hg_mem, eventually_all.2 fun i => σ.val_aeval_eq_eval t (p i), σ.nonzero_val_eventually hlast,
    σ.val_phi_finset_sum Finset.univ fun i => Polynomial.aeval t (p i) * u ^ (i : ℕ), σ.val_zero_eq_zero_cost_monotonicity_and_valuation_properties,
    eventually_all.2 fun i : Fin (d + 1) => σ.mul (Polynomial.aeval t (p i)) (u ^ (i : ℕ)),
    eventually_all.2 fun i : Fin (d + 1) => σ.val_map_pow u i,
    (σ.transcendental_log_height_tends_to_infinity ht K weighted_sum_bound_sieve_approximation_implications).eventually_ge_atTop (∑ i, (C i + C (Fin.last d)) + C0)]
    with n a1 a2 a3 a_le_t_minus_invR_times_J_with_Q iterated_double_bound_ackermann_five iterate_ack_four_le_ack_six a7 iterated_ackermann_bound_galois_descent_iterated_bounds a_9_le_g_r
  have box_power : ∀ i, K.subtype ((q i).eval (σ.approx_of_leq_R K n t)) = σ.val n (Polynomial.aeval t (p i)) := fun i => by
    rw [a3 i, ← hq i, ← subfield_elem_or_zero_coe a1]
    exact (Polynomial.eval_map_apply K.subtype _).symm
  have box_scalar_multiple : (q (Fin.last d)).eval (σ.approx_of_leq_R K n t) ≠ 0 := fun e => a_le_t_minus_invR_times_J_with_Q (by rw [← box_power, e, map_zero])
  have card_le_two_pow_threshold := valuation_compat_3 (fun i => (q i).eval (σ.approx_of_leq_R K n t)) (σ.approx_of_leq_R K n u) (fun e => box_scalar_multiple (congrFun e _))
    (K.subtype.injective (by
      rw [hrel, iterate_ack_four_le_ack_six] at iterated_double_bound_ackermann_five
      rw [map_zero, map_sum, iterated_double_bound_ackermann_five]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, box_power, a7, iterated_ackermann_bound_galois_descent_iterated_bounds, Subfield.coe_subtype, approx_of_leq_R, subfield_elem_or_zero_coe a2]))
  have complex_expression_le_bound := (logHeight_le_sum_ratios (fun i => (q i).eval (σ.approx_of_leq_R K n t)) box_scalar_multiple).trans (Finset.sum_le_sum
    (g := fun i => (((p i).natDegree : ℝ) + (p (Fin.last d)).natDegree) * logHeight₁ (σ.approx_of_leq_R K n t) +
      (C i + C (Fin.last d))) fun i _ => by
    have c1 := hC i (σ.approx_of_leq_R K n t)
    have c2 := hC (Fin.last d) (σ.approx_of_leq_R K n t)
    have matrix_divisibility_implies_subspace_preservation := logHeight₁_mul_le ((q i).eval (σ.approx_of_leq_R K n t)) ((q (Fin.last d)).eval (σ.approx_of_leq_R K n t))⁻¹
    rw [logHeight₁_inv, ← div_eq_mul_inv] at matrix_divisibility_implies_subspace_preservation
    rw [total_coeff_degree] at c1 c2
    linarith)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at complex_expression_le_bound
  linarith
end ultrafilter_limit_homomorphism

theorem singleton_is_compact {A : hermitian_complex_structure dual_algebraic_closure_Q 2} (hA : complex_structure_matrix A) : transcendence_degree_at_most_one {A} := by
  intro L _ _ y b hb h
  by_contra hlt
  let y' : Fin 2 → IntermediateField.adjoin dual_algebraic_closure_Q (Set.range y) := fun j =>
    ⟨y (b.succAbove j), IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩⟩
  have htop : IntermediateField.adjoin dual_algebraic_closure_Q (Set.range y') = ⊤ := by
    refine adjoin_range_eq_top_of_le y' (IntermediateField.adjoin_le_iff.2 ?_)
    rintro _ ⟨i, rfl⟩
    rcases Fin.eq_self_or_eq_succAbove b i with rfl | ⟨j, rfl⟩
    · rw [hb]; exact one_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin dual_algebraic_closure_Q (Set.range y')) (IntermediateField.adjoin dual_algebraic_closure_Q (Set.range y)) :=
    ⟨fun u => IntermediateField.isAlgebraic_adjoin_iff.1
      (isAlgebraic_algebraMap (⟨u, htop.ge trivial⟩ : IntermediateField.adjoin dual_algebraic_closure_Q (Set.range y')))⟩
  have : FaithfulSMul dual_algebraic_closure_Q (IntermediateField.adjoin dual_algebraic_closure_Q (Set.range y)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  have hind : AlgebraicIndependent dual_algebraic_closure_Q fun j => y (b.succAbove j) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite dual_algebraic_closure_Q y' (by
      rw [Cardinal.mk_fin]
      exact Cardinal.two_le_iff_one_lt.2 (not_le.1 hlt))).1.map' (f := IntermediateField.val _)
      Subtype.val_injective
  let r : Fin 3 → MvPolynomial (Fin 2) dual_algebraic_closure_Q := Fin.insertNth b 1 X
  have hr : ∀ (M : Type) [Field M] [Algebra dual_algebraic_closure_Q M] (x : Fin 3 → M), x b = 1 →
      aeval (fun j => x (b.succAbove j)) (aeval r A) = aeval x A := fun M _ _ x hx => by
    have e : (fun i => aeval (fun j => x (b.succAbove j)) (r i)) = x := funext fun i => by
      rcases Fin.eq_self_or_eq_succAbove b i with rfl | ⟨j, rfl⟩
      · simp [r, hx]
      · simp [r]
    rw [comp_aeval_apply, e]
  have h0 : aeval r A = 0 := algebraicIndependent_iff.1 hind _ ((hr L y hb).trans (h A rfl))
  refine mul_ne_zero hA.1 (X_ne_zero b) (MvPolynomial.funext fun x => ?_)
  rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_right]
  intro hx
  have h1 := hr dual_algebraic_closure_Q (fun i => (x b)⁻¹ * x i) (inv_mul_cancel₀ hx)
  rw [h0, map_zero] at h1
  exact (mul_eq_zero.1 (h1.trans (eval_homogeneous_scaling_derivation_conductor_valuation hA.2 _ x)).symm).resolve_left (pow_ne_zero _ (inv_ne_zero hx))

theorem ultrafilter_limit_in_subfield (U : Ultrafilter ℕ) (K : Subfield dual_algebraic_closure_Q) [NumberField K] {ι : Type} (w : ℕ → ι → dual_algebraic_closure_Q)
    (hw : ∀ n i, w n i ∈ K) (g : germ_of_type U)
    (hg : g ∈ IntermediateField.adjoin dual_algebraic_closure_Q (Set.range fun i => ((fun n => w n i : ℕ → dual_algebraic_closure_Q) : germ_of_type U))) :
    ∃ (K' : Subfield dual_algebraic_closure_Q) (f : ℕ → dual_algebraic_closure_Q), NumberField K' ∧ (f : germ_of_type U) = g ∧ ∀ n, f n ∈ K' := by
  induction hg using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨K, _, inferInstance, rfl, fun n => hw n i⟩
  | algebraMap c =>
    obtain ⟨K', h1, h2⟩ := subgroup_eigenvalue_algebraicity {c}
    exact ⟨K', fun _ => c, h1, rfl, fun _ => h2 c (Finset.mem_singleton_self c)⟩
  | add x y _ _ hx hy =>
    obtain ⟨K1, f1, _, rfl, h1⟩ := hx
    obtain ⟨K2, f2, _, rfl, h2⟩ := hy
    exact ⟨K1 ⊔ K2, f1 + f2, number_field_sup_is_number_field K1 K2, rfl, fun n =>
      add_mem (le_sup_left (a := K1) (h1 n)) (le_sup_right (b := K2) (h2 n))⟩
  | inv x _ hx =>
    obtain ⟨K1, f1, h0, rfl, h1⟩ := hx
    exact ⟨K1, f1⁻¹, h0, rfl, fun n => inv_mem (h1 n)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨K1, f1, _, rfl, h1⟩ := hx
    obtain ⟨K2, f2, _, rfl, h2⟩ := hy
    exact ⟨K1 ⊔ K2, f1 * f2, number_field_sup_is_number_field K1 K2, rfl, fun n =>
      mul_mem (le_sup_left (a := K1) (h1 n)) (le_sup_right (b := K2) (h2 n))⟩

theorem congruence_one_map_shift {N : ℕ} (U : Ultrafilter ℕ) (K : Subfield dual_algebraic_closure_Q) [NumberField K] (z : ℕ → Fin (N + 1) → dual_algebraic_closure_Q)
    (hK : ∀ n i, z n i ∈ K) (hz : ∀ p : Fin (N + 1) → dual_algebraic_closure_Q, ∀ᶠ n in U, ∀ c : dual_algebraic_closure_Q, z n ≠ c • p)
    (W : Set (hermitian_complex_structure dual_algebraic_closure_Q N)) (hW : all_homogeneous_derivation_conductor_valuation W) (hd : transcendence_degree_at_most_one W) (h : ∀ᶠ n in U, ∀ A ∈ W, eval (z n) A = 0) :
    ∃ (P : valuation_ring_structure dual_algebraic_closure_Q N) (σ : ultrafilter_limit_homomorphism U P.Φ), σ.proportional_to_val P.y z := by
  classical
  obtain ⟨b, hb⟩ : ∃ b, ∀ᶠ n in U, z n b ≠ 0 := by
    by_contra hcon
    have h1 : ∀ b, ∀ᶠ n in U, z n b = 0 := fun b =>
      (Ultrafilter.eventually_not.2 fun h => hcon ⟨b, h⟩).mono fun n h => not_not.1 h
    obtain ⟨n, h2, h3⟩ := ((eventually_all.2 h1).and (hz 0)).exists
    exact h3 0 (funext fun i => by simpa using h2 i)
  let w : ℕ → Fin (N + 1) → dual_algebraic_closure_Q := fun n i => (z n b)⁻¹ * z n i
  let Y : Fin (N + 1) → germ_of_type U := fun i => ((fun n => w n i : ℕ → dual_algebraic_closure_Q) : germ_of_type U)
  have hY : Y b = 1 := Germ.coe_eq.2 (hb.mono fun n h => inv_mul_cancel₀ h)
  let Φ := IntermediateField.adjoin dual_algebraic_closure_Q (Set.range Y)
  let y : Fin (N + 1) → Φ := fun i => ⟨Y i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  have htop : IntermediateField.adjoin dual_algebraic_closure_Q (Set.range y) = ⊤ := adjoin_range_eq_top_of_le y le_rfl
  have pred_trace : Algebra.trdeg dual_algebraic_closure_Q Φ ≤ 1 := hd (germ_of_type U) Y b hY fun A hA => by
    obtain ⟨m, hm⟩ := hW A hA
    refine (aeval_eq_germ_eval U w A).trans (Germ.coe_eq.2 (h.mono fun n hn => ?_))
    exact (eval_homogeneous_scaling_derivation_conductor_valuation hm _ _).trans (by rw [hn A hA, mul_zero])
  obtain ⟨i0, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ : ∃ i, Transcendental dual_algebraic_closure_Q (y i) := by
    by_contra hcon
    have h1 : ∀ i, ∃ c : dual_algebraic_closure_Q, ∀ᶠ n in U, w n i = c := fun i => by
      by_contra h2
      exact hcon ⟨i, transcendental_iff_not_in_k.2 fun c e => h2 ⟨c, Germ.coe_eq.1 (congrArg Subtype.val e)⟩⟩
    choose p hp using h1
    obtain ⟨n, h2, h3, h4⟩ := ((eventually_all.2 hp).and ((hz p).and hb)).exists
    exact h3 (z n b) (funext fun i => by
      rw [Pi.smul_apply, ← h2 i, smul_eq_mul, mul_inv_cancel_left₀ h4])
  have : transcendental_extension_class_derivation_conductor_valuation dual_algebraic_closure_Q Φ := trdeg_one_transcendental_structure y htop pred_trace kernel_preservation_bounded_height_polynomials_and_eigenform_exi
  choose K' f hK' hf hfK using fun u : Φ =>
    ultrafilter_limit_in_subfield U K w (fun n i => mul_mem (inv_mem (hK n b)) (hK n i)) u.1 u.2
  refine ⟨⟨Φ, y, b, Subtype.ext hY, htop⟩, ⟨fun n u => f u n, fun u v => ?_, fun u v => ?_, fun c => ?_,
    fun G => ?_⟩, ?_⟩
  · exact Germ.coe_eq.1 ((hf (u + v)).trans (congrArg₂ (· + ·) (hf u).symm (hf v).symm))
  · exact Germ.coe_eq.1 ((hf (u * v)).trans (congrArg₂ (· * ·) (hf u).symm (hf v).symm))
  · exact Germ.coe_eq.1 (hf (algebraMap dual_algebraic_closure_Q Φ c))
  · induction G using Finset.induction_on with
    | empty => exact ⟨K, inferInstance, fun u hu => absurd hu (Finset.notMem_empty u)⟩
    | insert u G _ ih =>
      obtain ⟨K1, _, h1⟩ := ih
      have := hK' u
      refine ⟨K' u ⊔ K1, number_field_sup_is_number_field _ _, fun v ratio_le_sum_cross => ?_⟩
      rcases Finset.mem_insert.1 ratio_le_sum_cross with rfl | ratio_le_sum_cross
      · exact Eventually.of_forall fun n => le_sup_left (a := K' v) (hfK v n)
      · exact (h1 v ratio_le_sum_cross).mono fun n hn => le_sup_right (b := K1) hn
  · filter_upwards [hb, eventually_all.2 fun i => Germ.coe_eq.1 (hf (y i))] with n h1 h2
    refine ⟨z n b, h1, fun i => ?_⟩
    have h3 : f (y i) n = (z n b)⁻¹ * z n i := h2 i
    show z n i = z n b * f (y i) n
    rw [h3, mul_inv_cancel_left₀ h1]

theorem over_morphism_nonempty {N : ℕ} {U : Ultrafilter ℕ} (f : homogeneous_injective_system dual_algebraic_closure_Q N) {P' P : valuation_ring_structure dual_algebraic_closure_Q N} (σ' : ultrafilter_limit_homomorphism U P'.Φ) (σ : ultrafilter_limit_homomorphism U P.Φ)
    {z' z : ℕ → Fin (N + 1) → dual_algebraic_closure_Q} (h' : σ'.proportional_to_val P'.y z') (h : σ.proportional_to_val P.y z)
    (hz : ∀ᶠ n in U, z n = f.primrec_fst_of_tuple (z' n)) : Nonempty (Over f P' P) := by
  have key : ∀ᶠ n in U, σ'.val n (f.primrec_fst_of_tuple P'.y P.b) ≠ 0 ∧
      ∀ i, σ.val n (P.y i) * σ'.val n (f.primrec_fst_of_tuple P'.y P.b) = σ'.val n (f.primrec_fst_of_tuple P'.y i) := by
    filter_upwards [h', h, hz, σ.val_phi_one, eventually_all.2 fun i => σ'.val_phi_aeval P'.y (f.F i)]
      with n ⟨c', hc', e'⟩ ⟨c, hc, e⟩ a1 a2 a3
    have box_power : ∀ i, c * σ.val n (P.y i) = c' ^ f.d * σ'.val n (f.primrec_fst_of_tuple P'.y i) := fun i => by
      rw [← e i, a1, show z' n = fun i => c' * σ'.val n (P'.y i) from funext e', homogeneous_injective_system.primrec_fst_of_tuple, homogeneous_injective_system.primrec_fst_of_tuple, a3 i]
      exact eval_homogeneous_scaling_derivation_conductor_valuation (f.hom i) c' _
    have box_scalar_multiple := box_power P.b
    rw [P.one, a2, mul_one] at box_scalar_multiple
    refine ⟨fun h0 => hc (by rw [box_scalar_multiple, h0, mul_zero]), fun i => mul_left_cancel₀ (pow_ne_zero f.d hc') ?_⟩
    rw [← box_power i, box_scalar_multiple]
    ring
  have kernel_nonzero : f.primrec_fst_of_tuple P'.y P.b ≠ 0 := fun h0 => by
    rw [h0] at key
    obtain ⟨n, h1, h2⟩ := (key.and σ'.val_zero_eq_zero_cost_monotonicity_and_valuation_properties).exists
    exact h1.1 h2
  have hy : ∀ i, σ'.ring_hom_to_ultrapower ((f.primrec_fst_of_tuple P'.y P.b)⁻¹ * f.primrec_fst_of_tuple P'.y i) = σ.ring_hom_to_ultrapower (P.y i) := fun i => by
    have h1 : σ.ring_hom_to_ultrapower (P.y i) * σ'.ring_hom_to_ultrapower (f.primrec_fst_of_tuple P'.y P.b) = σ'.ring_hom_to_ultrapower (f.primrec_fst_of_tuple P'.y i) :=
      Germ.coe_eq.2 (key.mono fun n hn => hn.2 i)
    rw [map_mul, map_inv₀, ← h1, mul_comm, mul_inv_cancel_right₀ ((map_ne_zero σ'.ring_hom_to_ultrapower).2 kernel_nonzero)]
  have hmem : ∀ u, σ.ring_hom_to_ultrapower u ∈ σ'.ring_hom_to_ultrapower.range := fun u => by
    have h1 : IntermediateField.adjoin dual_algebraic_closure_Q (Set.range P.y) ≤ σ'.ring_hom_to_ultrapower.fieldRange.comap σ.ring_hom_to_ultrapower :=
      IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact ⟨_, hy i⟩)
    exact h1 (P.gen.ge trivial)
  choose φ hφ using fun u => (AlgHom.mem_range _).1 (hmem u)
  have inj : Function.Injective σ'.ring_hom_to_ultrapower := σ'.ring_hom_to_ultrapower.toRingHom.injective
  exact ⟨⟨{ toFun := φ
            map_one' := inj (by rw [hφ, map_one, map_one])
            map_mul' := fun a b => inj (by rw [hφ, map_mul, map_mul, hφ, hφ])
            map_zero' := inj (by rw [hφ, map_zero, map_zero])
            map_add' := fun a b => inj (by rw [hφ, map_add, map_add, hφ, hφ])
            commutes' := fun c => inj (by rw [hφ, AlgHom.commutes, AlgHom.commutes]) },
    (f.primrec_fst_of_tuple P'.y P.b)⁻¹, fun i => inj ((hφ _).trans (hy i).symm)⟩⟩

end
end E291425
