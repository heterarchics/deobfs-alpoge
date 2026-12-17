import Proofs.valuation_roth_reduction
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace reduction_valuation_roth
open MvPolynomial IntermediateField Filter E291425 ENNReal
noncomputable section

structure ultrafilter_limit_structure_reduction_valuation_roth : Type 1 where
  I : Type
  U : Ultrafilter I
  J : I → ℝ
  tendsto_coe_completion : Tendsto J U atTop

namespace ultrafilter_limit_structure_reduction_valuation_roth
variable (σ : ultrafilter_limit_structure_reduction_valuation_roth) {ι : Type} [Fintype ι]
abbrev Q : Type := Germ (σ.U : Filter σ.I) dual_algebraic_closure_Q
instance : Algebra dual_algebraic_closure_Q σ.Q := ((Germ.coeRingHom (σ.U : Filter σ.I)).comp (Pi.constRingHom σ.I dual_algebraic_closure_Q)).toAlgebra
instance : CharZero σ.Q := charZero_of_injective_algebraMap (algebraMap dual_algebraic_closure_Q σ.Q).injective
instance : IsAlgClosed σ.Q := .of_exists_root _ fun p hm hi => by
  obtain ⟨P, rfl, h1, h2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective (f := Germ.coeRingHom (σ.U : Filter σ.I)) Quot.mk_surjective p) hm
  choose x hx using fun i => IsAlgClosed.exists_root (P.map (Pi.evalRingHom (fun _ => dual_algebraic_closure_Q) i))
    (Polynomial.natDegree_pos_iff_degree_pos.1 (by rw [h2.natDegree_map, h1]; exact hi.natDegree_pos)).ne'
  refine ⟨Germ.coeRingHom _ x, ?_⟩
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, show P.eval x = 0 from funext fun i =>
    (Polynomial.eval₂_at_apply (Pi.evalRingHom (fun _ => dual_algebraic_closure_Q) i) x).symm.trans ((Polynomial.eval_map _ _).symm.trans (hx i)),
    map_zero]
def rep (a : σ.Q) : σ.I → dual_algebraic_closure_Q := Quotient.out a
def limsup_ratio (f : σ.I → ℝ) : ℝ≥0∞ := limsup (fun i => ENNReal.ofReal (f i / σ.J i)) σ.U
def norm_tuple (a : ι → σ.Q) : ℝ≥0∞ := σ.limsup_ratio fun i => weighted_sum_sieve_parameters_and_approximation fun j => σ.rep (a j) i
def abs_val (a : σ.Q) : ℝ≥0∞ := σ.limsup_ratio fun i => conductor_measure (σ.rep a i)
def bounded_degree_ultraproduct_valuation_measure (a : σ.Q) (D : ℕ) : Prop := ∀ᶠ i in σ.U, (minpoly ℚ (σ.rep a i)).natDegree ≤ D
def choice_admissibility (a : σ.Q) : Prop := (∃ D, σ.bounded_degree_ultraproduct_valuation_measure a D) ∧ σ.abs_val a = 0 ∧ σ.norm_tuple ![1, a] ≠ ⊤

structure valuation_ring_structure (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] where
  O : ValuationSubring Ω
  φ : O →+* σ.Q
  lift_to_over_mk : Over dual_algebraic_closure_Q O
  const : ∀ c, φ ⟨_, lift_to_over_mk c⟩ = algebraMap _ _ c
  ker : ∀ a : O, φ a = 0 ↔ O.valuation a < 1
open Classical in
def valuation_ring_structure.val {σ : ultrafilter_limit_structure_reduction_valuation_roth} {Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (e : σ.valuation_ring_structure Ω) (a : Ω) : σ.Q :=
  if h : a ∈ e.O then e.φ ⟨a, h⟩ else 0

theorem rep_coe_eq_ultraproduct_valuation_measure (a : σ.Q) : ((σ.rep a : σ.I → dual_algebraic_closure_Q) : σ.Q) = a := Quotient.out_eq' a
theorem rep_of_coe_eventually_eq (f : σ.I → dual_algebraic_closure_Q) : ∀ᶠ i in σ.U, σ.rep (f : σ.Q) i = f i := Germ.coe_eq.1 (σ.rep_coe_eq_ultraproduct_valuation_measure _)
theorem ultraproduct_eq_iff_ae {a b : σ.Q} : a = b ↔ ∀ᶠ i in σ.U, σ.rep a i = σ.rep b i := ⟨fun h => h ▸ .of_forall fun _ => rfl, fun h =>
  (σ.rep_coe_eq_ultraproduct_valuation_measure a).symm.trans ((Germ.coe_eq.2 h).trans (σ.rep_coe_eq_ultraproduct_valuation_measure b))⟩
theorem rep_coe_eventually_eq {a : σ.Q} {f : σ.I → dual_algebraic_closure_Q} (h : a = f) : ∀ᶠ i in σ.U, σ.rep a i = f i := h ▸ σ.rep_of_coe_eventually_eq f
theorem rep_one_eventually : ∀ᶠ i in σ.U, σ.rep 1 i = 1 := σ.rep_of_coe_eventually_eq fun _ => 1
theorem rep_zero_eventually : ∀ᶠ i in σ.U, σ.rep 0 i = 0 := σ.rep_of_coe_eventually_eq fun _ => 0
theorem pred_comp_constant (c : dual_algebraic_closure_Q) : ∀ᶠ i in σ.U, σ.rep (algebraMap dual_algebraic_closure_Q σ.Q c) i = c := σ.rep_of_coe_eventually_eq fun _ => c
theorem rep_add (a b : σ.Q) : ∀ᶠ i in σ.U, σ.rep (a + b) i = σ.rep a i + σ.rep b i :=
  σ.rep_coe_eventually_eq (f := σ.rep a + σ.rep b) (by rw [Germ.coe_add, rep_coe_eq_ultraproduct_valuation_measure, rep_coe_eq_ultraproduct_valuation_measure])
theorem ultraproduct_rep_mul (a b : σ.Q) : ∀ᶠ i in σ.U, σ.rep (a * b) i = σ.rep a i * σ.rep b i :=
  σ.rep_coe_eventually_eq (f := σ.rep a * σ.rep b) (by rw [Germ.coe_mul, rep_coe_eq_ultraproduct_valuation_measure, rep_coe_eq_ultraproduct_valuation_measure])
theorem rep_inv (a : σ.Q) : ∀ᶠ i in σ.U, σ.rep a⁻¹ i = (σ.rep a i)⁻¹ :=
  σ.rep_coe_eventually_eq (f := (σ.rep a)⁻¹) (by rw [Germ.coe_inv, rep_coe_eq_ultraproduct_valuation_measure])
theorem rep_pow (a : σ.Q) (n : ℕ) : ∀ᶠ i in σ.U, σ.rep (a ^ n) i = σ.rep a i ^ n :=
  σ.rep_coe_eventually_eq (f := σ.rep a ^ n) (by rw [Germ.coe_pow, rep_coe_eq_ultraproduct_valuation_measure])
theorem rep_eq_zero_iff (a : σ.Q) : ∀ᶠ i in σ.U, σ.rep a i = 0 ↔ a = 0 := by
  rcases eq_or_ne a 0 with rfl | h
  · exact σ.rep_zero_eventually.mono fun i h => by simp [h]
  · exact (Ultrafilter.eventually_not.2 fun e => h ((σ.rep_coe_eq_ultraproduct_valuation_measure a).symm.trans (Germ.coe_eq.2 e))).mono fun i e =>
      iff_of_false e h
theorem nonzero_family_nonzero_ae {a : ι → σ.Q} (h : a ≠ 0) : ∀ᶠ i in σ.U, (fun j => σ.rep (a j) i) ≠ 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  exact (σ.rep_eq_zero_iff (a j)).mono fun i h e => hj (h.1 (congrFun e j))
theorem rep_aeval {τ : Type} (y : τ → σ.Q)
    (P : MvPolynomial τ dual_algebraic_closure_Q) : ∀ᶠ i in σ.U, σ.rep (aeval y P) i = aeval (fun j => σ.rep (y j) i) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [aeval_C]; exact σ.pred_comp_constant c
  | add p q hp hq => filter_upwards [hp, hq, σ.rep_add (aeval y p) (aeval y q)] with i a b c; rw [map_add, map_add, c, a, b]
  | mul_X p j hp => filter_upwards [hp, σ.ultraproduct_rep_mul (aeval y p) (y j)] with i a c; rw [map_mul, map_mul, aeval_X, aeval_X, c, a]
theorem rep_ring_hom_properties (a b : σ.Q) (c : dual_algebraic_closure_Q) (n : ℕ) : ∀ᶠ i in σ.U, σ.rep (a + b) i = σ.rep a i + σ.rep b i ∧
    σ.rep (a * b) i = σ.rep a i * σ.rep b i ∧ σ.rep a⁻¹ i = (σ.rep a i)⁻¹ ∧ σ.rep (a ^ n) i = σ.rep a i ^ n ∧
    σ.rep (algebraMap dual_algebraic_closure_Q σ.Q c) i = c ∧ (σ.rep a i = 0 ↔ a = 0) := (σ.rep_add a b).and ((σ.ultraproduct_rep_mul a b).and ((σ.rep_inv a).and
    ((σ.rep_pow a n).and ((σ.pred_comp_constant c).and (σ.rep_eq_zero_iff a)))))
theorem rep_polynomial_degree_coeff (χ : Polynomial σ.Q) : ∃ p : σ.I → Polynomial dual_algebraic_closure_Q, (∀ᶠ i in σ.U, (p i).natDegree = χ.natDegree ∧
    ∀ n, (p i).coeff n = 0 ∧ χ.coeff n = 0 ∨ n ∈ χ.support ∧ (p i).coeff n = σ.rep (χ.coeff n) i) ∧
    ∀ a, ∀ᶠ i in σ.U, σ.rep (χ.eval a) i = (p i).eval (σ.rep a i) ∧
      σ.rep (χ.derivative.eval a) i = (p i).derivative.eval (σ.rep a i) := by
  obtain ⟨P, hP⟩ : ∃ P : Polynomial (σ.I → dual_algebraic_closure_Q), ∀ n, P.coeff n = if n ∈ χ.support then σ.rep (χ.coeff n) else 0 :=
    ⟨∑ n ∈ χ.support, Polynomial.monomial n (σ.rep (χ.coeff n)), fun n => by
      simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']⟩
  have e : P.map (Germ.coeRingHom (σ.U : Filter σ.I)) = χ := Polynomial.ext fun n => by
    rw [Polynomial.coeff_map, hP]
    split_ifs with h
    exacts [σ.rep_coe_eq_ultraproduct_valuation_measure _, (map_zero _).trans (Polynomial.notMem_support_iff.1 h).symm]
  have ev : ∀ (P : Polynomial (σ.I → dual_algebraic_closure_Q)) (a : σ.Q), ∀ᶠ i in σ.U, σ.rep ((P.map (Germ.coeRingHom (σ.U : Filter σ.I))).eval a) i =
      (P.map (Pi.evalRingHom (fun _ => dual_algebraic_closure_Q) i)).eval (σ.rep a i) := fun P a =>
    (σ.rep_coe_eventually_eq (f := P.eval (σ.rep a)) (by
      rw [Polynomial.eval_map]
      exact (congrArg (P.eval₂ _) (σ.rep_coe_eq_ultraproduct_valuation_measure a).symm).trans (Polynomial.eval₂_at_apply _ (σ.rep a)))).mono fun i h =>
      h.trans ((Polynomial.eval₂_at_apply (Pi.evalRingHom (fun _ => dual_algebraic_closure_Q) i) _).symm.trans (Polynomial.eval_map _ _).symm)
  refine ⟨fun i => P.map (Pi.evalRingHom (fun _ => dual_algebraic_closure_Q) i), ?_, fun a => ?_⟩
  · filter_upwards [(eventually_all_finset χ.support).2 fun n _ => σ.rep_eq_zero_iff (χ.coeff n)] with i h
    have c : ∀ n, (P.map (Pi.evalRingHom (fun _ => dual_algebraic_closure_Q) i)).coeff n = 0 ∧ χ.coeff n = 0 ∨
        n ∈ χ.support ∧ (P.map (Pi.evalRingHom (fun _ => dual_algebraic_closure_Q) i)).coeff n = σ.rep (χ.coeff n) i := fun n => by
      rw [Polynomial.coeff_map, hP]
      split_ifs with h
      exacts [.inr ⟨h, rfl⟩, .inl ⟨rfl, Polynomial.notMem_support_iff.1 h⟩]
    refine ⟨Polynomial.natDegree_eq_of_degree_eq (congrArg Finset.max (Finset.ext fun n => ?_)), c⟩
    rw [Polynomial.mem_support_iff, Polynomial.mem_support_iff]
    rcases c n with q | q
    exacts [by simp only [q.1, q.2, ne_eq, not_true], by rw [q.2, Ne, h n q.1]]
  · simpa only [← Polynomial.derivative_map, e] using (ev P a).and (ev P.derivative a)
theorem const_map_witt_vector_valuation_filtration_2 {X : Type} (Φ : ℕ → σ.I → X → Prop) (hm : ∀ n n' i x, n ≤ n' → Φ n' i x → Φ n i x)
    (h : ∀ n, ∀ᶠ i in σ.U, ∃ x, Φ n i x) : ∃ x : σ.I → X, ∀ n, ∀ᶠ i in σ.U, Φ n i (x i) := by
  classical
  obtain ⟨x, hx⟩ := ((h 0).mono fun i h =>
    Nat.findGreatest_spec (P := fun n => ∃ x, Φ n i x) (Nat.zero_le ⌊σ.J i⌋₊) h).choice
  refine ⟨x, fun n => ?_⟩
  filter_upwards [hx, h n, σ.tendsto_coe_completion.eventually_ge_atTop n] with i a b c
  exact hm _ _ _ _ (Nat.le_findGreatest (Nat.le_floor c) b) a

def ultrafilter_limsup (f : σ.I → ℝ≥0∞) : ℝ≥0∞ := limsup (fun i => f i / ENNReal.ofReal (σ.J i)) σ.U
theorem ultrafilter_limsup_tendsto (f : σ.I → ℝ≥0∞) : Tendsto (fun i => f i / ENNReal.ofReal (σ.J i)) σ.U (nhds (σ.ultrafilter_limsup f)) := by
  have h : Tendsto (fun i => f i / ENNReal.ofReal (σ.J i)) σ.U (nhds _) :=
    (σ.U.map fun i => f i / ENNReal.ofReal (σ.J i)).le_nhds_lim
  rwa [ultrafilter_limsup, h.limsup_eq]
theorem limit_of_eventually_constant (f : σ.I → ℝ) : σ.limsup_ratio f = σ.ultrafilter_limsup fun i => ENNReal.ofReal (f i) := limsup_congr ((σ.tendsto_coe_completion.eventually_gt_atTop 0).mono fun _ h => ofReal_div_of_pos h)
theorem ultrafilter_limsup_mono {f g : σ.I → ℝ≥0∞} (h : ∀ᶠ i in σ.U, f i ≤ g i) : σ.ultrafilter_limsup f ≤ σ.ultrafilter_limsup g := le_of_tendsto_of_tendsto (σ.ultrafilter_limsup_tendsto f) (σ.ultrafilter_limsup_tendsto g)
  (h.mono fun _ h => ENNReal.div_le_div_right h _)
theorem ultrafilter_limsup_add (f g : σ.I → ℝ≥0∞) : σ.ultrafilter_limsup (fun i => f i + g i) = σ.ultrafilter_limsup f + σ.ultrafilter_limsup g := tendsto_nhds_unique (σ.ultrafilter_limsup_tendsto _)
  (by simpa only [ENNReal.add_div] using (σ.ultrafilter_limsup_tendsto f).add (σ.ultrafilter_limsup_tendsto g))
theorem ultrafilter_limsup_smul {c : ℝ≥0∞} (hc : c ≠ ⊤) (f : σ.I → ℝ≥0∞) : σ.ultrafilter_limsup (fun i => c * f i) = c * σ.ultrafilter_limsup f := tendsto_nhds_unique (σ.ultrafilter_limsup_tendsto _)
  (by simpa only [mul_div_assoc] using ENNReal.Tendsto.const_mul (σ.ultrafilter_limsup_tendsto f) (.inr hc))
theorem upper_density_const_zero {c : ℝ≥0∞} (hc : c ≠ ⊤) : σ.ultrafilter_limsup (fun _ => c) = 0 := tendsto_nhds_unique (σ.ultrafilter_limsup_tendsto _)
  (ENNReal.div_top (a := c) ▸ ENNReal.Tendsto.const_div (tendsto_ofReal_atTop.comp σ.tendsto_coe_completion) (.inr hc))
theorem upper_density_comparison {f g : σ.I → ℝ} {p q C : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : ∀ᶠ i in σ.U, p * f i ≤ q * g i + C) :
    ENNReal.ofReal p * σ.limsup_ratio f ≤ ENNReal.ofReal q * σ.limsup_ratio g := by
  rw [limit_of_eventually_constant, limit_of_eventually_constant, ← σ.ultrafilter_limsup_smul ofReal_ne_top, ← σ.ultrafilter_limsup_smul ofReal_ne_top, ← add_zero (σ.ultrafilter_limsup fun i => .ofReal q * _),
    ← σ.upper_density_const_zero (c := .ofReal C) ofReal_ne_top, ← ultrafilter_limsup_add]
  refine σ.ultrafilter_limsup_mono (h.mono fun i h => ?_)
  rw [← ofReal_mul hp, ← ofReal_mul hq]
  exact (ofReal_le_ofReal h).trans ofReal_add_le
theorem upper_density_add_le (f g : σ.I → ℝ) : σ.limsup_ratio (fun i => f i + g i) ≤ σ.limsup_ratio f + σ.limsup_ratio g := by
  rw [limit_of_eventually_constant, limit_of_eventually_constant, limit_of_eventually_constant, ← ultrafilter_limsup_add]
  exact σ.ultrafilter_limsup_mono (.of_forall fun i => ofReal_add_le)
theorem upper_density_J_eq_one : σ.limsup_ratio σ.J = 1 := (limsup_congr ((σ.tendsto_coe_completion.eventually_gt_atTop 0).mono fun _ h => by
  rw [div_self h.ne', ofReal_one])).trans (limsup_const 1)
theorem upper_density_bound_eventual {f : σ.I → ℝ} {c : ℝ} (h : σ.limsup_ratio f < ENNReal.ofReal c) : ∀ᶠ i in σ.U, f i ≤ c * σ.J i := ((eventually_lt_of_limsup_lt h).and (σ.tendsto_coe_completion.eventually_gt_atTop 0)).mono
  fun _ h => (div_le_iff₀ h.2).1 (ofReal_lt_ofReal_iff'.1 h.1).1.le
theorem upper_density_congr {f g : σ.I → ℝ} (h : ∀ᶠ i in σ.U, f i = g i) : σ.limsup_ratio f = σ.limsup_ratio g :=
  limsup_congr (h.mono fun _ h => by rw [h])
theorem rep_valuation_scale_invariant (a : ι → σ.Q) {c : σ.Q} (hc : c ≠ 0) :
    ∀ᶠ i in σ.U, weighted_sum_sieve_parameters_and_approximation (fun j => σ.rep ((c • a) j) i) = weighted_sum_sieve_parameters_and_approximation fun j => σ.rep (a j) i :=
  ((eventually_all.2 fun j => σ.ultraproduct_rep_mul c (a j)).and (σ.rep_eq_zero_iff c)).mono fun _ h =>
    (congrArg weighted_sum_sieve_parameters_and_approximation (funext h.1)).trans (height_smul_invariant_reduction_valuation_roth _ (mt h.2.1 hc))
theorem conjugation_element_smul_zeta (a : ι → σ.Q) {c : σ.Q} (hc : c ≠ 0) : σ.norm_tuple (c • a) = σ.norm_tuple a := σ.upper_density_congr (σ.rep_valuation_scale_invariant a hc)
theorem product_additive {ι' : Type} [Fintype ι'] {a : ι → σ.Q} {b : ι' → σ.Q} (ha : a ≠ 0) (hb : b ≠ 0) :
    σ.norm_tuple (fun p : ι × ι' => a p.1 * b p.2) = σ.norm_tuple a + σ.norm_tuple b := by
  rw [norm_tuple, σ.upper_density_congr (((eventually_all.2 fun p : ι × ι' => σ.ultraproduct_rep_mul (a p.1) (b p.2)).and ((σ.nonzero_family_nonzero_ae ha).and
    (σ.nonzero_family_nonzero_ae hb))).mono fun _ h => (congrArg weighted_sum_sieve_parameters_and_approximation (funext h.1)).trans (height_mul_additive h.2.1 h.2.2)), norm_tuple, norm_tuple, limit_of_eventually_constant, limit_of_eventually_constant, limit_of_eventually_constant,
    ← ultrafilter_limsup_add]
  simp only [ofReal_add (abs_log_height_nonneg _) (abs_log_height_nonneg _)]
theorem constant_zero_ultraproduct_valuation_measure (c : σ.Q) : σ.norm_tuple (fun _ : ι => c) = 0 := by simp [norm_tuple, limsup_ratio, height_const_zero]
section
variable {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (a : ι → Ω)
theorem valuation_le_sup_valuation (i : ι) : O.valuation (a i) ≤ value_group_of_family O a := Finset.le_sup (f := fun i => O.valuation (a i)) (Finset.mem_univ i)
theorem sup_valuation_attained_ultraproduct_valuation_measure : ∃ o : Option ι, value_group_of_family O a = O.valuation (o.elim 0 a) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨none, by simp [value_group_of_family]; rfl⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => O.valuation (a i)
  exact ⟨some j, hj⟩
theorem valuation_monotone_bound (f : O.ValueGroup → O.ValueGroup) (pair_zero_eq_eq : f 0 = 0) {d} (h : ∀ i, f (O.valuation (a i)) ≤ d) :
    f (value_group_of_family O a) ≤ d := by
  obtain ⟨_ | j, e⟩ := sup_valuation_attained_ultraproduct_valuation_measure O a <;> rw [e]
  exacts [by simp [pair_zero_eq_eq], h j]
theorem sup_valuation_mul (g : Ω) (a : ι → Ω) : value_group_of_family O (g • a) = O.valuation g * value_group_of_family O a :=
  le_antisymm (Finset.sup_le fun i _ => (map_mul _ g (a i)).trans_le (mul_le_mul_right (valuation_le_sup_valuation O a i) _))
    (valuation_monotone_bound O a _ (mul_zero _) fun i => (map_mul _ g (a i)).ge.trans (valuation_le_sup_valuation O (g • a) i))
end
theorem exists_power_family (b : ι → σ.Q) (n : ℕ) : ∃ (ι' : Type) (_ : Fintype ι') (b' : ι' → σ.Q), (∀ O, value_group_of_family O b' = value_group_of_family O b ^ n) ∧
    (b ≠ 0 → b' ≠ 0) ∧ ∀ᶠ i in σ.U, weighted_sum_sieve_parameters_and_approximation (fun j => σ.rep (b' j) i) = n * weighted_sum_sieve_parameters_and_approximation fun j => σ.rep (b j) i := by
  rcases eq_or_ne n 0 with rfl | h
  · exact ⟨Unit, inferInstance, fun _ => 1, fun O => by simp [value_group_of_family], fun _ e => one_ne_zero (congrFun e ()),
      .of_forall fun i => by simp [height_const_zero]⟩
  refine ⟨ι, inferInstance, fun j => b j ^ n, fun O => le_antisymm (Finset.sup_le fun i _ => (map_pow _ _ _).trans_le
    (pow_le_pow_left' (valuation_le_sup_valuation O b i) n)) (valuation_monotone_bound O b (· ^ n) (zero_pow h) fun i => (map_pow _ _ _).ge.trans
      (valuation_le_sup_valuation O (fun j => b j ^ n) i)), fun h0 e => h0 (funext fun j => eq_zero_of_pow_eq_zero (congrFun e j)),
    (eventually_all.2 fun j => σ.rep_pow (b j) n).mono fun i e => (congrArg weighted_sum_sieve_parameters_and_approximation (funext e)).trans (height_pow_reduction_valuation_roth _ n)⟩

theorem exists_valuation_subring_from_filter (B : ℕ → σ.I → dual_algebraic_closure_Q → Prop) (h1 : ∀ N N', ∃ M, ∀ i a b, B N i a → B N' i b → B M i (a * b) ∧ B M i (a + b))
    (h2 : ∀ i a, B 1 i a ∨ B 1 i a⁻¹) (h3 : ∀ c, ∃ N, ∀ i, B N i c) : ∃ O : ValuationSubring σ.Q, Over dual_algebraic_closure_Q O ∧ ∀ x y, y ≠ 0 →
      (O.valuation x ≤ O.valuation y ↔ ∃ N, ∀ᶠ i in σ.U, B N i (σ.rep x i / σ.rep y i)) := by
  let A : Subalgebra dual_algebraic_closure_Q σ.Q :=
    { carrier := {a | ∃ N, ∀ᶠ i in σ.U, B N i (σ.rep a i)}
      mul_mem' := fun {a b} ⟨N, h⟩ ⟨N', h'⟩ => (h1 N N').imp fun M e => ((σ.ultraproduct_rep_mul a b).and (h.and h')).mono fun i h =>
        h.1 ▸ (e i _ _ h.2.1 h.2.2).1
      add_mem' := fun {a b} ⟨N, h⟩ ⟨N', h'⟩ => (h1 N N').imp fun M e => ((σ.rep_add a b).and (h.and h')).mono fun i h =>
        h.1 ▸ (e i _ _ h.2.1 h.2.2).2
      algebraMap_mem' := fun c => (h3 c).imp fun N e => (σ.pred_comp_constant c).mono fun i h => h.symm ▸ e i }
  refine ⟨.ofSubring A.toSubring fun a => (Ultrafilter.eventually_or.1 ((σ.rep_inv a).mono fun i h =>
    (h ▸ h2 i _ : B 1 i (σ.rep a i) ∨ B 1 i (σ.rep a⁻¹ i)))).imp (fun h => ⟨1, h⟩) fun h => ⟨1, h⟩, A.algebraMap_mem,
    fun x y hy => ?_⟩
  rw [← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 hy)), ← map_div₀, ValuationSubring.valuation_le_one_iff]
  refine exists_congr fun N => eventually_congr (((σ.ultraproduct_rep_mul x y⁻¹).and (σ.rep_inv y)).mono fun i h => ?_)
  rw [div_eq_mul_inv, h.1, h.2, div_eq_mul_inv]
theorem exists_valuation_subring_from_family (q : σ.I → proper_valuation_subring) : ∃ O : ValuationSubring σ.Q, Over dual_algebraic_closure_Q O ∧ ∀ x y, O.valuation x ≤ O.valuation y ↔
    ∃ N : ℕ, 0 < N ∧ ∀ᶠ i in σ.U, (q i).v N * (q i).v (σ.rep x i) ≤ (q i).v (σ.rep y i) := by
  obtain ⟨O, h1, h2⟩ := σ.exists_valuation_subring_from_filter (fun N i a => 0 < N ∧ (N : dual_algebraic_closure_Q) * a ∈ (q i).1) (fun N N' => ⟨N * N', fun i a b h h' =>
    ⟨⟨mul_pos h.1 h'.1, by convert mul_mem h.2 h'.2 using 1; push_cast; ring⟩, mul_pos h.1 h'.1, by
      convert add_mem (mul_mem (_root_.natCast_mem _ N') h.2) (mul_mem (_root_.natCast_mem _ N) h'.2) using 1; push_cast; ring⟩⟩)
    (fun i a => by simpa using (q i).1.mem_or_inv_mem a) fun c => (norm_le_one_clears_denominator c).imp fun N h i => ⟨h.1, h.2 _⟩
  refine ⟨O, h1, fun x y => ?_⟩
  rcases eq_or_ne y 0 with rfl | hy
  · rw [map_zero, le_zero_iff, map_eq_zero]
    refine ⟨fun e => ⟨1, one_pos, by simp [e]⟩, fun ⟨N, hN, h⟩ => ?_⟩
    obtain ⟨i, a, b, c⟩ := (h.and (σ.rep_zero_eventually.and (σ.rep_eq_zero_iff x))).exists
    exact c.1 (by simpa [b, hN.ne'] using a)
  refine (h2 x y hy).trans (exists_congr fun N => ?_)
  rw [eventually_and, eventually_const]
  refine and_congr_right' (eventually_congr ((σ.rep_eq_zero_iff y).mono fun i h => ?_))
  rw [← ValuationSubring.valuation_le_one_iff, ← mul_div_assoc, map_div₀, map_mul,
    div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (mt h.1 hy)))]
theorem exists_valuation_subring_from_infinite_places (v : σ.I → NumberField.InfinitePlace dual_algebraic_closure_Q) : ∃ O : ValuationSubring σ.Q, Over dual_algebraic_closure_Q O ∧ ∀ x y,
    O.valuation x ≤ O.valuation y ↔ ∃ N : ℕ, ∀ᶠ i in σ.U, v i (σ.rep x i) ≤ N * v i (σ.rep y i) := by
  obtain ⟨O, h1, h2⟩ := σ.exists_valuation_subring_from_filter (fun N i a => v i a ≤ N) (fun N N' => ⟨N * N' + (N + N'), fun i a b h h' => by
      push_cast
      exact ⟨(map_mul _ _ _).trans_le ((mul_le_mul h h' (apply_nonneg _ _) N.cast_nonneg).trans
        (le_add_of_nonneg_right (by positivity))), ((v i).1.add_le a b).trans ((add_le_add h h').trans
          (le_add_of_nonneg_left (by positivity)))⟩⟩)
    (fun i a => by
      rw [map_inv₀, Nat.cast_one]
      exact (le_total _ _).imp_right inv_le_one_of_one_le₀) fun c => by
      obtain ⟨C, hC⟩ := (Set.finite_range fun w : NumberField.InfinitePlace (number_field_data.gen fun _ : Unit => c).F =>
        w ⟨c, number_field_data.mem_3 (fun _ => c) ()⟩).bddAbove
      exact ⟨⌈C⌉₊, fun i => (hC ⟨(v i).comap (algebraMap _ dual_algebraic_closure_Q), rfl⟩).trans (Nat.le_ceil C)⟩
  refine ⟨O, h1, fun x y => ?_⟩
  rcases eq_or_ne y 0 with rfl | hy
  · rw [map_zero, le_zero_iff, map_eq_zero]
    refine ⟨fun e => ⟨1, by simp [e]⟩, fun ⟨N, h⟩ => ?_⟩
    obtain ⟨i, a, b, c⟩ := (h.and (σ.rep_zero_eventually.and (σ.rep_eq_zero_iff x))).exists
    rw [b, map_zero, mul_zero] at a
    exact c.1 (not_not.1 fun e => (NumberField.InfinitePlace.pos_iff.2 e).not_ge a)
  refine (h2 x y hy).trans (exists_congr fun N => eventually_congr ((σ.rep_eq_zero_iff y).mono fun i h => ?_))
  rw [map_div₀, div_le_iff₀ (NumberField.InfinitePlace.pos_iff.2 (mt h.1 hy))]
theorem uniform_bound_from_pointwise_ultraproduct_valuation_measure {X : Type} (Ψ : ℕ → σ.I → X → Prop) (hm : ∀ N N' i x, N ∣ N' → 0 < N' → Ψ N i x → Ψ N' i x)
    (h : ∀ x : σ.I → X, ∃ N, 0 < N ∧ ∀ᶠ i in σ.U, Ψ N i (x i)) : ∃ N, 0 < N ∧ ∀ᶠ i in σ.U, ∀ x, Ψ N i x := by
  by_contra e
  obtain ⟨x, hx⟩ := σ.const_map_witt_vector_valuation_filtration_2 (fun n i x => ¬ Ψ n.factorial i x) (fun n n' i x l => mt (hm _ _ i x
    (Nat.factorial_dvd_factorial l) n'.factorial_pos)) fun n =>
      (Ultrafilter.eventually_not.2 fun h => e ⟨_, n.factorial_pos, h⟩).mono fun i => not_forall.1
  obtain ⟨N, hN, h⟩ := h x
  obtain ⟨i, a, b⟩ := (h.and (hx N)).exists
  exact b (hm _ _ _ _ (Nat.dvd_factorial hN le_rfl) N.factorial_pos a)
theorem uniform_bound_from_pointwise_indexed (Ψ : ℕ → σ.I → ι → Prop) (hm : ∀ N N' i x, N ∣ N' → 0 < N' → Ψ N i x → Ψ N' i x)
    (h : ∀ j, ∃ N, 0 < N ∧ ∀ᶠ i in σ.U, Ψ N i j) : ∃ N, 0 < N ∧ ∀ᶠ i in σ.U, ∀ x, Ψ N i x := by
  choose N h0 h using h
  have p := Finset.prod_pos (s := Finset.univ) fun j _ => h0 j
  exact ⟨_, p, eventually_all.2 fun j => (h j).mono fun i => hm _ _ _ _ (Finset.dvd_prod_of_mem N (Finset.mem_univ j)) p⟩
theorem transfer {ι' B : Type} [Fintype ι'] [Fintype B] (a : ι → σ.Q) (b : ι' → σ.Q) (x : B → σ.Q)
    (h : ∀ O : ValuationSubring σ.Q, Over dual_algebraic_closure_Q O → ∃ β, value_group_of_family O a ≤ O.valuation (x β) * value_group_of_family O b) :
    ∃ N : ℕ, 0 < N ∧ ∀ᶠ i in σ.U, (∀ v : NumberField.InfinitePlace dual_algebraic_closure_Q, ∃ β,
      ⨆ j, v (σ.rep (a j) i) ≤ N * (v (σ.rep (x β) i) * ⨆ j, v (σ.rep (b j) i))) ∧ ∀ O : proper_valuation_subring, ∃ β,
        O.v N * value_group_of_family O.1 (fun j => σ.rep (a j) i) ≤ O.v (σ.rep (x β) i) * value_group_of_family O.1 fun j => σ.rep (b j) i := by
  have coeff_lift_surjective : ∀ (O : proper_valuation_subring) {N N' : ℕ} {s t}, N ∣ N' → O.v N * s ≤ t → O.v N' * s ≤ t := fun O N _ s t ⟨k, e⟩ l => by
    rw [e, Nat.cast_mul, map_mul, mul_right_comm]
    exact (mul_le_of_le_one_right' ((O.1.valuation_le_one_iff _).2 (natCast_mem _ k))).trans l
  have sigma_fst_is_nat_fn : ∀ {N N' : ℕ} {s t : ℝ}, N ≤ N' → 0 ≤ t → s ≤ N * t → s ≤ N' * t := fun d p l =>
    l.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 d) p)
  have nn : ∀ (v : NumberField.InfinitePlace dual_algebraic_closure_Q) c (y : ι' → dual_algebraic_closure_Q), 0 ≤ v c * ⨆ j, v (y j) := fun v c y =>
    mul_nonneg (apply_nonneg _ _) (Real.iSup_nonneg fun _ => apply_nonneg _ _)
  have h' : ∀ O, Over dual_algebraic_closure_Q O → ∃ (β : B) (o : Option ι'), ∀ j, O.valuation (a j) ≤ O.valuation (x β * o.elim 0 b) :=
    fun O hO => (h O hO).imp fun β l => (sup_valuation_attained_ultraproduct_valuation_measure O b).imp fun o e j => (valuation_le_sup_valuation O a j).trans (by rwa [map_mul, ← e])
  obtain ⟨N, hN, h1⟩ := σ.uniform_bound_from_pointwise_ultraproduct_valuation_measure (fun N i (v : NumberField.InfinitePlace dual_algebraic_closure_Q) => ∃ β,
      ⨆ j, v (σ.rep (a j) i) ≤ N * (v (σ.rep (x β) i) * ⨆ j, v (σ.rep (b j) i)))
    (fun N N' i v d p => Exists.imp fun β => sigma_fst_is_nat_fn (Nat.le_of_dvd p d) (nn _ _ _)) fun v => by
      obtain ⟨O, hO, e⟩ := σ.exists_valuation_subring_from_infinite_places v
      obtain ⟨β, o, l⟩ := h' O hO
      refine (σ.uniform_bound_from_pointwise_indexed (fun N i j => v i (σ.rep (a j) i) ≤ N * v i (σ.rep (x β * o.elim 0 b) i))
        (fun N N' i v d p => sigma_fst_is_nat_fn (Nat.le_of_dvd p d) (apply_nonneg _ _)) fun j => ((e _ _).1 (l j)).elim fun N q =>
          ⟨N + 1, N.succ_pos, q.mono fun i => sigma_fst_is_nat_fn N.le_succ (apply_nonneg _ _)⟩).imp fun N => And.imp_right fun q => ?_
      filter_upwards [q, σ.ultraproduct_rep_mul (x β) (o.elim 0 b), σ.rep_zero_eventually] with i q e1 e0
      refine ⟨β, Real.iSup_le (fun j => (q j).trans (mul_le_mul_of_nonneg_left ?_ N.cast_nonneg))
        (mul_nonneg N.cast_nonneg (nn _ _ _))⟩
      rw [e1, map_mul]
      rcases o with _ | j
      · simpa [e0] using nn _ _ _
      · exact mul_le_mul_of_nonneg_left (le_ciSup (f := fun j => v i (σ.rep (b j) i)) (Finite.bddAbove_range _) j)
          (apply_nonneg _ _)
  obtain ⟨N', hN', h2⟩ := σ.uniform_bound_from_pointwise_ultraproduct_valuation_measure (fun N i (O : proper_valuation_subring) => ∃ β,
      O.v N * value_group_of_family O.1 (fun j => σ.rep (a j) i) ≤ O.v (σ.rep (x β) i) * value_group_of_family O.1 fun j => σ.rep (b j) i)
    (fun N N' i O d _ => Exists.imp fun β => coeff_lift_surjective O d) fun v => by
      obtain ⟨O, hO, e⟩ := σ.exists_valuation_subring_from_family v
      obtain ⟨β, o, l⟩ := h' O hO
      refine (σ.uniform_bound_from_pointwise_indexed (fun N i j => (v i).v N * (v i).v (σ.rep (a j) i) ≤ (v i).v (σ.rep (x β * o.elim 0 b) i))
        (fun N N' i _ d _ => coeff_lift_surjective _ d) fun j => (e _ _).1 (l j)).imp fun N => And.imp_right fun q => ?_
      filter_upwards [q, σ.ultraproduct_rep_mul (x β) (o.elim 0 b), σ.rep_zero_eventually] with i q e1 e0
      refine ⟨β, valuation_monotone_bound _ _ _ (mul_zero _) fun j => (q j).trans ?_⟩
      rw [e1, map_mul]
      rcases o with _ | j
      · simp [e0]
      · exact mul_le_mul_right (valuation_le_sup_valuation _ (fun j => σ.rep (b j) i) j) _
  exact ⟨N * N', mul_pos hN hN', (h1.and h2).mono fun i q => ⟨fun v => (q.1 v).imp fun β =>
    sigma_fst_is_nat_fn (Nat.le_mul_of_pos_right N hN') (nn _ _ _), fun O => (q.2 O).imp fun β => coeff_lift_surjective O (dvd_mul_left N' N)⟩⟩
theorem valuation_inequality_to_logarithmic_bound {ι' : Type} [Fintype ι'] (a : ι → σ.Q) (b : ι' → σ.Q) (ha : a ≠ 0) (p q : ℕ) {g : σ.Q} (hg : g ≠ 0)
    (h : ∀ O : ValuationSubring σ.Q, Over dual_algebraic_closure_Q O → O.valuation g * value_group_of_family O a ^ p ≤ value_group_of_family O b ^ q) :
    ∃ C : ℝ, ∀ᶠ i in σ.U, p * weighted_sum_sieve_parameters_and_approximation (fun j => σ.rep (a j) i) ≤ q * weighted_sum_sieve_parameters_and_approximation (fun j => σ.rep (b j) i) + C := by
  obtain ⟨τ, _, a', a1, a2, a3⟩ := σ.exists_power_family a p
  obtain ⟨τ', _, b', box_power, -, card_le_two_pow_threshold⟩ := σ.exists_power_family b q
  obtain ⟨N, hN, ht⟩ := σ.transfer (g • a') b' (fun _ : Unit => 1) fun O hO =>
    ⟨(), by rw [sup_valuation_mul, a1, box_power, map_one, one_mul]; exact h O hO⟩
  refine ⟨2 * Real.log N, ?_⟩
  filter_upwards [ht, a3, card_le_two_pow_threshold, σ.rep_valuation_scale_invariant a' hg, σ.nonzero_family_nonzero_ae (smul_ne_zero hg (a2 ha)), σ.rep_one_eventually] with i t e1 e2 phi_preserves_sum_condition n bounded_rational_projection_from_linear_map
  have := height_inequality_enumerated (b := fun j => σ.rep (b' j) i) n trivial_bounded_log_height 0 0 N hN (by simpa only [bounded_rational_projection_from_linear_map, pow_zero] using t.1)
    (by simpa only [bounded_rational_projection_from_linear_map, pow_zero] using t.2)
  simp only [Nat.cast_zero, zero_mul, add_zero] at this
  rwa [ofReal_le_ofReal_iff (add_nonneg (abs_log_height_nonneg _) (by positivity)), phi_preserves_sum_condition, e1, e2] at this
theorem valuation_bound_by_minpoly_degree {ι' : Type} [Fintype ι'] (a : ι → σ.Q) (b : ι' → σ.Q) (ha : a ≠ 0) (p q : ℕ) {g : σ.Q} (hg : g ≠ 0)
    (h : ∀ O : ValuationSubring σ.Q, Over dual_algebraic_closure_Q O → O.valuation g * value_group_of_family O a ^ p ≤ value_group_of_family O b ^ q) :
    p * σ.norm_tuple a ≤ q * σ.norm_tuple b := (σ.valuation_inequality_to_logarithmic_bound a b ha p q hg h).elim fun _ h => by
  have := σ.upper_density_comparison p.cast_nonneg q.cast_nonneg h
  rwa [ofReal_natCast, ofReal_natCast] at this

section
variable {σ} {Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (e : σ.valuation_ring_structure Ω)
theorem valuation_ring_structure.val_equals_phi (a : e.O) : e.val a = e.φ a := dif_pos a.2
theorem valuation_ring_structure.valuation_val_mul {a b : Ω} (ha : a ∈ e.O) (hb : b ∈ e.O) : e.val (a * b) = e.val a * e.val b :=
  (e.val_equals_phi (⟨a, ha⟩ * ⟨b, hb⟩)).trans ((map_mul _ _ _).trans (by rw [← e.val_equals_phi, ← e.val_equals_phi]))
theorem valuation_ring_structure.valuation_additive_height_bound_algebraic_independence {a b : Ω} (ha : a ∈ e.O) (hb : b ∈ e.O) : e.val (a + b) = e.val a + e.val b :=
  (e.val_equals_phi (⟨a, ha⟩ + ⟨b, hb⟩)).trans ((map_add _ _ _).trans (by rw [← e.val_equals_phi, ← e.val_equals_phi]))
theorem valuation_ring_structure.val_map_pow {a : Ω} (ha : a ∈ e.O) (n : ℕ) : e.val (a ^ n) = e.val a ^ n :=
  (e.val_equals_phi (⟨a, ha⟩ ^ n)).trans ((map_pow _ _ _).trans (by rw [← e.val_equals_phi]))
theorem valuation_ring_structure.valuation_preserved_on_base (c : dual_algebraic_closure_Q) : e.val (algebraMap dual_algebraic_closure_Q Ω c) = algebraMap dual_algebraic_closure_Q σ.Q c :=
  (e.val_equals_phi ⟨_, e.lift_to_over_mk c⟩).trans (e.const c)
theorem valuation_ring_structure.val_ne_zero_iff_unit_ultraproduct_valuation_measure {a : Ω} (ha : a ∈ e.O) : e.val a ≠ 0 ↔ e.O.valuation a = 1 := by
  rw [e.val_equals_phi ⟨a, ha⟩, Ne, e.ker, not_lt]
  exact ⟨((e.O.valuation_le_one_iff a).2 ha).antisymm, Eq.ge⟩
theorem valuation_ring_structure.val_inverse {b : Ω} (h : e.O.valuation b = 1) : b⁻¹ ∈ e.O ∧ e.val b⁻¹ = (e.val b)⁻¹ := by
  have m : b⁻¹ ∈ e.O := (e.O.valuation_le_one_iff _).1 (by rw [map_inv₀, h, inv_one])
  refine ⟨m, eq_inv_of_mul_eq_one_left ?_⟩
  rw [← e.valuation_val_mul m ((e.O.valuation_le_one_iff _).1 h.le), inv_mul_cancel₀ ((map_ne_zero _).1 (h.trans_ne one_ne_zero))]
  exact (e.val_equals_phi 1).trans (map_one _)
theorem valuation_ring_structure.val_ring_homomorphism_properties {a b : Ω} (ha : a ∈ e.O) (hb : b ∈ e.O) (c : dual_algebraic_closure_Q) : e.val (a + b) = e.val a + e.val b ∧
    e.val (a * b) = e.val a * e.val b ∧ e.val (c • a) = algebraMap dual_algebraic_closure_Q σ.Q c * e.val a ∧ (e.val a ≠ 0 ↔ e.O.valuation a = 1) ∧
    ∀ n : ℤ, e.O.valuation b = 1 → a * b ^ n ∈ e.O ∧ e.val (a * b ^ n) = e.val a * e.val b ^ n := by
  refine ⟨e.valuation_additive_height_bound_algebraic_independence ha hb, e.valuation_val_mul ha hb, by rw [Algebra.smul_def, e.valuation_val_mul (e.lift_to_over_mk c) ha, e.valuation_preserved_on_base], e.val_ne_zero_iff_unit_ultraproduct_valuation_measure ha,
    fun n h => ?_⟩
  obtain ⟨m, q⟩ := e.val_inverse h
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, zpow_natCast, e.valuation_val_mul ha (pow_mem hb n), e.val_map_pow hb]
    exact ⟨mul_mem ha (pow_mem hb n), rfl⟩
  · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow, e.valuation_val_mul ha (pow_mem m n), e.val_map_pow m, q]
    exact ⟨mul_mem ha (pow_mem m n), rfl⟩
theorem valuation_ring_structure.val_phi_aeval {τ : Type} {y : τ → Ω} (hy : ∀ i, y i ∈ e.O) (P : MvPolynomial τ dual_algebraic_closure_Q) :
    aeval y P ∈ e.O ∧ e.val (aeval y P) = aeval (e.val ∘ y) P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [aeval_C, aeval_C]; exact ⟨e.lift_to_over_mk c, e.valuation_preserved_on_base c⟩
  | add p q hp hq => rw [map_add, map_add, e.valuation_additive_height_bound_algebraic_independence hp.1 hq.1, hp.2, hq.2]; exact ⟨add_mem hp.1 hq.1, rfl⟩
  | mul_X p j hp => rw [map_mul, map_mul, aeval_X, aeval_X, e.valuation_val_mul hp.1 (hy j), hp.2]; exact ⟨mul_mem hp.1 (hy j), rfl⟩
theorem valuation_ring_structure.tensor_lift_to_omega (E : IntermediateField dual_algebraic_closure_Q Ω) (h : ∀ a ∈ E, a ∈ e.O) :
    ∃ ψ : E →ₐ[dual_algebraic_closure_Q] σ.Q, ∀ a : E, ψ a = e.val a := ⟨⟨e.φ.comp ((algebraMap E Ω).codRestrict e.O fun a => h a a.2), e.const⟩,
    fun a => (e.val_equals_phi ⟨a, h a a.2⟩).symm⟩
theorem valuation_ring_structure.comp (O : ValuationSubring σ.Q) (hO : Over dual_algebraic_closure_Q O) : ∃ O' : ValuationSubring Ω, Over dual_algebraic_closure_Q O' ∧
    ∀ a b, a ∈ e.O → e.O.valuation b = 1 →
      (O'.valuation a ≤ O'.valuation b ↔ O.valuation (e.val a) ≤ O.valuation (e.val b)) := by
  have m : ∀ a, a ∈ (O.toSubring.comap e.φ).map e.O.subtype ↔ a ∈ e.O ∧ e.val a ∈ O := fun a =>
    ⟨fun ⟨b, h1, h2⟩ => h2 ▸ ⟨b.2, (e.val_equals_phi b).symm ▸ h1⟩, fun h => ⟨⟨a, h.1⟩, (e.val_equals_phi ⟨a, h.1⟩ ▸ h.2 :), rfl⟩⟩
  have t : ∀ a ∈ e.O, (a ∈ e.O ∧ e.val a ∈ O) ∨ (a⁻¹ ∈ e.O ∧ e.val a⁻¹ ∈ O) := fun a ha => by
    by_cases h : e.val a = 0
    · exact .inl ⟨ha, h ▸ zero_mem O⟩
    obtain ⟨h1, h2⟩ := e.val_inverse ((e.val_ne_zero_iff_unit_ultraproduct_valuation_measure ha).1 h)
    exact (O.mem_or_inv_mem _).imp (And.intro ha) fun q => ⟨h1, h2 ▸ q⟩
  refine ⟨.ofSubring ((O.toSubring.comap e.φ).map e.O.subtype) fun a => ?_, fun c => (m _).2 ⟨e.lift_to_over_mk c, e.valuation_preserved_on_base c ▸ hO c⟩,
    fun a b ha hb => ?_⟩
  · rw [m, m]
    exact (e.O.mem_or_inv_mem a).elim (t a) fun h => by simpa only [inv_inv] using (t _ h).symm
  · obtain ⟨h1, h2⟩ := e.val_inverse hb
    rw [← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero _).1 (hb.trans_ne one_ne_zero)))), ← map_div₀,
      ← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 ((e.val_ne_zero_iff_unit_ultraproduct_valuation_measure ((e.O.valuation_le_one_iff _).1 hb.le)).2 hb))), ← map_div₀,
      ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff, div_eq_mul_inv, div_eq_mul_inv, ← h2,
      ← e.valuation_val_mul ha h1]
    exact (m _).trans (and_iff_right (mul_mem ha h1))
end
end ultrafilter_limit_structure_reduction_valuation_roth

end
end reduction_valuation_roth
