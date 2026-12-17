import Proofs.derivation_approximation
set_option autoImplicit false

namespace derivation_approximation_framework.dvr_transcendence_basis_embedding.field_lifting_and_implicit_function
open IntermediateField Set transcendence_bounded_freeness.dual_pair_separation.J reduction_valuation_roth Submodule
variable {k Ω L S σ τ κ : Type} [Field k] [Field Ω] [Field L] [Field S] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
  {O : ValuationSubring L} {φ : O →+* S}
def reduction_structure_residue_map_module_structure (φ : O →+* S) (a : L) (b : S) : Prop := ∃ h, φ ⟨a, h⟩ = b
namespace reduction_structure_residue_map_module_structure
variable {a a' : L} {b b' : S}
theorem mul (p : reduction_structure_residue_map_module_structure φ a b) (q : reduction_structure_residue_map_module_structure φ a' b') : reduction_structure_residue_map_module_structure φ (a * a') (b * b') := ⟨mul_mem p.1 q.1, (map_mul φ ⟨a, p.1⟩ ⟨a', q.1⟩).trans (congrArg₂ _ p.2 q.2)⟩
theorem add (p : reduction_structure_residue_map_module_structure φ a b) (q : reduction_structure_residue_map_module_structure φ a' b') : reduction_structure_residue_map_module_structure φ (a + a') (b + b') := ⟨add_mem p.1 q.1, (map_add φ ⟨a, p.1⟩ ⟨a', q.1⟩).trans (congrArg₂ _ p.2 q.2)⟩
theorem pow (p : reduction_structure_residue_map_module_structure φ a b) (n : ℕ) : reduction_structure_residue_map_module_structure φ (a ^ n) (b ^ n) := ⟨pow_mem p.1 n, (map_pow φ ⟨a, p.1⟩ n).trans (congrArg (· ^ n) p.2)⟩
theorem equiv_refl_nat (n : ℕ) : reduction_structure_residue_map_module_structure φ n n := ⟨natCast_mem O n, map_natCast φ n⟩
theorem one_2 : reduction_structure_residue_map_module_structure φ 1 1 := ⟨one_mem O, map_one φ⟩
theorem finset_prod_x {ι : Type} [Fintype ι] {f : ι → L} {g : ι → S} (h : ∀ i, reduction_structure_residue_map_module_structure φ (f i) (g i)) : reduction_structure_residue_map_module_structure φ (∏ i, f i) (∏ i, g i) :=
  Finset.prod_hom_rel one_2 fun i _ _ => (h i).mul
theorem det {m : Matrix σ σ L} {m' : Matrix σ σ S} (h : ∀ i j, reduction_structure_residue_map_module_structure φ (m i j) (m' i j)) : reduction_structure_residue_map_module_structure φ m.det m'.det := by
  have e : O.subtype (Matrix.of fun i j => (⟨m i j, (h i j).1⟩ : O)).det = m.det := O.subtype.map_det _
  exact e ▸ ⟨Subtype.property _, (φ.map_det _).trans (congrArg _ (Matrix.ext fun i j => (h i j).2))⟩
variable [IsLocalHom φ]
theorem val (p : reduction_structure_residue_map_module_structure φ a b) (n : b ≠ 0) : O.valuation a = 1 := (O.valuation_eq_one_iff ⟨a, p.1⟩).1 (.of_map φ _ (p.2.trans_ne n).isUnit)
theorem inv_2 (p : reduction_structure_residue_map_module_structure φ a b) (n : b ≠ 0) : reduction_structure_residue_map_module_structure φ a⁻¹ b⁻¹ := by
  have m : a⁻¹ ∈ O := (O.valuation_le_one_iff _).1 (by rw [map_inv₀, p.val n, inv_one])
  have q := p.mul (⟨m, rfl⟩ : reduction_structure_residue_map_module_structure φ a⁻¹ _)
  rw [mul_inv_cancel₀ ((Valuation.ne_zero_iff _).1 ((p.val n).trans_ne one_ne_zero))] at q
  exact ⟨m, eq_inv_of_mul_eq_one_right (q.2.symm.trans (map_one φ))⟩
theorem of_target (p : reduction_structure_residue_map_module_structure φ a b) (h : O.valuation (a' - a) < 1) : reduction_structure_residue_map_module_structure φ a' b := by
  have m := (O.valuation_le_one_iff _).1 h.le
  simpa using add (⟨m, by_contra fun n => h.ne (val ⟨m, rfl⟩ n)⟩ : reduction_structure_residue_map_module_structure φ (a' - a) 0) p
end reduction_structure_residue_map_module_structure

theorem component_eval_map (e : κ ↪ σ) (m : Matrix σ σ S) (h : ∀ a, ∀ b ∉ range e, m a b = if a = b then 1 else 0) : m.det = (m.submatrix e e).det := by
  classical
  rw [Matrix.twoBlockTriangular_det' m (· ∈ range e) fun i p j q => (h i j q).trans (ite_eq_right fun z : i = j => q (z ▸ p)),
    show Matrix.toSquareBlockProp m (fun i => ¬ i ∈ range e) = 1 from Matrix.ext fun a b => (h _ _ b.2).trans (if_congr Subtype.ext_iff.symm rfl rfl),
    Matrix.det_one, mul_one]
  let := Subtype.fintype (· ∈ range e)
  exact (Matrix.det_submatrix_equiv_self (Equiv.ofInjective e e.2) (Matrix.toSquareBlockProp m (· ∈ range e))).symm
variable [Algebra Ω L] {D : κ → Derivation Ω L L}
theorem wronskian_scaling_wronskian_bound_scaling_valuation (μ : L) (ξ : κ → L) : derivative_matrix_determinant (D ·) (fun o => μ * o.elim 1 ξ) = μ ^ (Fintype.card κ + 1) * wronskian_det_derivation_valuation_bounds_6 D ξ := by
  have e : derivative_matrix_determinant (D ·) (·.elim 1 ξ) = wronskian_det_derivation_valuation_bounds_6 D ξ := component_eval_map .some _ fun a b n => by
    cases b with
    | none => cases a <;> simp
    | some b => exact (n ⟨b, rfl⟩).elim
  rw [← e, ← Fintype.card_option, derivative_matrix_determinant, derivative_matrix_determinant, ← Matrix.det_smul]
  refine Matrix.det_eq_of_forall_row_eq_smul_add_const (·.elim 0 fun a => D a μ / μ) none rfl fun a b => ?_
  cases a with
  | none => simp
  | some a =>
    simp only [Matrix.of_apply, Option.elim_some, Option.elim_none, Matrix.smul_apply, Derivation.leibniz, smul_eq_mul]
    rw [← mul_assoc, div_mul_cancel_of_imp fun z => by rw [z, map_zero], mul_comm (D a μ)]
section
variable {m : ℕ} {g : L} {γ γ' : O.ValueGroup}
theorem bound_scaling (h : cone_small_valuation D O m g γ) (a : L) (l : O.valuation a * γ ≤ γ') : cone_small_valuation D O m (a * g) γ' := h.imp fun _ u => ⟨u.1, (map_mul _ _ _).trans_le
  ((mul_le_mul_right u.2 _).trans ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_left l _)))⟩
theorem bound_integral_scaling (h : cone_small_valuation D O m g γ) {a : L} (l : a ∈ O) : cone_small_valuation D O m (a * g) γ := bound_scaling h a (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 l))
theorem bound_span (h : cone_small_valuation D O m g γ) (o : Over Ω O) : ∀ g' ∈ span Ω {g}, cone_small_valuation D O m g' γ := fun _ p =>
  (mem_span_singleton.1 p).elim fun c e => e ▸ (Algebra.smul_def c g).symm ▸ bound_integral_scaling h (o c)
theorem bound_jacobian_scaling {D' : κ → Derivation Ω L L} {J : L} (c : ∀ v, wronskian_det_derivation_valuation_bounds_6 D' v = J * wronskian_det_derivation_valuation_bounds_6 D v) : cone_small_valuation D' O m g γ ↔ cone_small_valuation D O m g (γ * O.valuation J ^ m) :=
  exists_congr fun v => and_congr_right fun _ => by rw [c, map_mul, mul_pow, mul_assoc]
variable [CharZero Ω] (height_function_diameter_properties_from_analyticity : height_function_diameter_properties_derivation_approximation_framework) {y : κ → L} (f : tangent_space_structure y D) (d : derivation_on_ideal_derivation_extension_algebraic Ω O)
include height_function_diameter_properties_from_analyticity f d
theorem bound_wronskian {x : Option κ → L} (h : ∀ o, cone_small_valuation D O m (x o) γ) : cone_small_valuation D O ((Fintype.card κ + 1) * m + 1) (derivative_matrix_determinant (D ·) x) (γ ^ (Fintype.card κ + 1)) := by
  obtain ⟨o, max_valuation⟩ := Finite.exists_max fun o => O.valuation (x o)
  have e : x ∘ Equiv.swap none o = fun b => x o * b.elim 1 fun a => x (Equiv.swap none o (some a)) / x o := funext fun b => by
    cases b with
    | none => simp
    | some a => exact (mul_div_cancel_of_imp' fun z => (Valuation.zero_iff _).1 (le_zero_iff.1 ((max_valuation _).trans_eq (by rw [z, map_zero])))).symm
  have q : derivative_matrix_determinant (D ·) x = (Equiv.Perm.sign (Equiv.swap none o) : ℤ) * derivative_matrix_determinant (D ·) (x ∘ Equiv.swap none o) :=
    (congrArg Matrix.det (Matrix.ext fun a b => by simp)).trans (Matrix.det_permute' (Equiv.swap none o) _)
  rw [q, e, wronskian_scaling_wronskian_bound_scaling_valuation, ← mul_one (γ ^ _)]
  refine bound_integral_scaling (((height_function_diameter_properties_from_analyticity Ω L f.fg κ y D f O d).2.2 _ _ _ ((h o).imp fun _ u => ⟨u.1, ?_⟩)).2.1 1 _ 1 ⟨_, fun a => (O.valuation_le_one_iff _).1
    ((map_div₀ _ _ _).trans_le (div_le_one_of_le₀ (max_valuation _) zero_le)), by rw [one_mul, pow_one]⟩) (intCast_mem O _)
  rw [map_pow, pow_mul', ← mul_pow]
  exact pow_le_pow_left' u.2 _
omit [Fintype κ] height_function_diameter_properties_from_analyticity d in
theorem state_predicate : FiniteDimensional (adjoin Ω (range y)) L ∧ Algebra.IsSeparable (adjoin Ω (range y)) L := by
  have := f.tb.isAlgebraic_field
  have := fg_top_iff.1 f.fg
  have := Algebra.EssFiniteType.of_comp Ω (adjoin Ω (range y)) L
  exact ⟨Algebra.finite_of_essFiniteType_of_isAlgebraic, inferInstance⟩
theorem valuation_log_sup {i : κ} (v : transcendence_basis_special_element Ω O y i) (u : uniform_random_variable O (y i)) (h : cone_small_valuation D O 1 g (O.valuation (y i)⁻¹)) : y i * g ∈ O := by
  rw [(height_function_diameter_properties_from_analyticity Ω L f.fg κ y D f O d).2.1 y i _ _ _ v u, show wronskian_det_derivation_valuation_bounds_6 D y = 1 from (congrArg _ (Matrix.ext f.dual)).trans Matrix.det_one, map_inv₀,
    le_inv_mul_iff₀ ((Valuation.pos_iff _).2 u.1), map_one, one_pow, ← map_mul] at h
  exact (O.valuation_le_one_iff _).1 h
end

theorem algebraic_identity_TEPQ {ι : Type} [Algebra k L] (N : Set L) (N' : Submodule k L) (gen : ∀ A ∈ N, ∀ ξ : κ → L, (∀ o : Option κ, (A * ∏ a, ξ a) * o.elim 1 ξ ∈ N) → A * wronskian_det_derivation_valuation_bounds_6 D ξ ∈ N')
    {x : ι → L} {ρ : L} {c : ℕ} (h : ∀ g ∈ span_of_images k x ^ (c + Fintype.card κ + 1), ρ * g ∈ N) : ∀ g ∈ bounded_growth_witness k (D ·) x * span_of_images k x ^ c, ρ * g ∈ N' := by
  refine (mul_le (P := N'.comap (LinearMap.mulLeft k ρ))).2 fun a p b q =>
    (span_le (p := (N'.comap (LinearMap.mulLeft k ρ)).comap (LinearMap.mulRight k b))).2 (range_subset_iff.2 fun I => ?_) p
  show ρ * (derivative_matrix_determinant (D ·) (x ∘ I) * b) ∈ N'
  have mm : ∀ (J : κ → ι) o, ρ * (b * (∏ a, x (J a)) * x o) ∈ N := fun J o => h _ (by
    rw [pow_succ, pow_add, ← Finset.card_univ, ← Finset.prod_const]
    exact mul_mem_mul (mul_mem_mul q (Finset.prod_hom_rel (r := fun a (U : Submodule k L) => a ∈ U) (one_le.1 le_rfl)
      fun a _ _ => mul_mem_mul (subset_span ⟨J a, rfl⟩))) (subset_span ⟨o, rfl⟩))
  by_cases z : x (I none) = 0
  · rw [show derivative_matrix_determinant (D ·) (x ∘ I) = 0 from Matrix.det_eq_zero_of_column_eq_zero none fun a => by cases a <;> simp [z], zero_mul, mul_zero]
    exact zero_mem _
  obtain ⟨ξ, e⟩ : ∃ ξ : κ → L, ∀ o, x (I o) = x (I none) * o.elim 1 ξ :=
    ⟨fun a => x (I (some a)) / x (I none), Option.forall.2 ⟨(mul_one _).symm, fun a => (mul_div_cancel₀ _ z).symm⟩⟩
  rw [show x ∘ I = _ from funext e, wronskian_scaling_wronskian_bound_scaling_valuation]
  convert gen _ (mm (fun _ => I none) (I none)) ξ fun o => ?_ using 1
  · rw [Finset.prod_const, Finset.card_univ]
    ring
  · convert mm (fun a => I (some a)) (I o) using 1
    rw [e o, Finset.prod_congr rfl fun a _ => e (some a), Finset.prod_mul_distrib]
    simp only [Option.elim_some]
    ring

variable [Algebra k L] [Algebra k S]
theorem mapped_sub (c : ∀ c : k, reduction_structure_residue_map_module_structure φ (algebraMap k L c) (algebraMap k S c)) {M : Submodule k L} (f : M.FG) {π : L} (h : ∀ g ∈ M, π * g ∈ O) :
    ∃ N : Submodule k S, N.FG ∧ ∀ b, b ∈ N ↔ ∃ g ∈ M, reduction_structure_residue_map_module_structure φ (π * g) b := by
  have := Module.Finite.iff_fg.2 f
  let ψ : M →ₗ[k] S := ⟨⟨fun g => φ ⟨_, h g g.2⟩, fun a b => (congrArg φ (Subtype.ext (mul_add π _ _))).trans (map_add φ _ _)⟩, fun a g =>
    (congrArg φ (Subtype.ext ((mul_smul_comm a π g.1).trans (Algebra.smul_def _ _)))).trans (((c a).mul ⟨h g g.2, rfl⟩).2.trans (Algebra.smul_def _ _).symm)⟩
  exact ⟨LinearMap.range ψ, Module.Finite.iff_fg.1 inferInstance, fun b => ⟨fun ⟨g, e⟩ => ⟨g, g.2, _, e⟩, fun ⟨g, m, _, e⟩ => ⟨⟨g, m⟩, e⟩⟩⟩
variable (k φ) in
def main_approximation_statement_valuation_ideal_approximation (i : σ) : Prop := ∀ (u : σ → L) E (w : {j // j ≠ i} → S) Δ, tangent_space_structure (k := k) u E → transcendence_basis_special_element k O u i → uniform_random_variable O (u i) → (∀ j, reduction_structure_residue_map_module_structure φ (u j.1) (w j)) → tangent_space_structure (k := k) w Δ →
  ∀ g η A h r, reduction_structure_residue_map_module_structure φ g (A * ∏ j, h j) → reduction_structure_residue_map_module_structure φ (u i * η) (A ^ (r + 1) * (∏ j, h j) ^ r * wronskian_det_derivation_valuation_bounds_6 Δ h) → ∃ m, reduction_structure_residue_map_module_structure φ (u i * m) (A * wronskian_det_derivation_valuation_bounds_6 Δ h) ∧
    ∀ U, derivation_on_ideal_derivation_extension_algebraic k U → ∀ a, ∀ β ≠ (0 : L), cone_small_valuation E U a g (U.valuation β) → cone_small_valuation E U ((r + 1) * a + 1) η (U.valuation β ^ (r + 1)) → cone_small_valuation E U (a + 1) m (U.valuation β)

theorem eval_pair_zero_min [CharZero k] [Algebra k Ω] [IsScalarTower k Ω L] (lifted_char_poly_eval : implies_full_data) (valuation_extension_property_instance : valuation_extension_property_derivation_approximation_framework) (height_function_diameter_properties_from_analyticity : height_function_diameter_properties_derivation_approximation_framework) (rel : multivariate_polynomial_vanishing_condition) (log : godel_class_exists) {t : τ → Ω} {y : κ → L} {i : τ}
    {s : {j // j ≠ i} → S} {y' : κ → S} {Δ : κ → Derivation (adjoin k (range s)) S S} (local_hom_preserves_valuation : main_approximation_statement_valuation_ideal_approximation k φ (.inl i : τ ⊕ κ)) (fg : field_extension_finitely_generated k L)
    (monomial_weight : transcendence_basis_special_element k O (Sum.elim (algebraMap Ω L ∘ t) y) (.inl i)) (value_group_s : Function.Surjective φ) (lo : IsLocalHom φ) (cs : ∀ c : k, reduction_structure_residue_map_module_structure φ (algebraMap k L c) (algebraMap k S c))
    (hs : ∀ j, reduction_structure_residue_map_module_structure φ (algebraMap Ω L (t j.1)) (s j)) (hy : ∀ j, reduction_structure_residue_map_module_structure φ (y j) (y' j)) (f : tangent_space_structure y D) (f' : tangent_space_structure y' Δ) {γ : ∀ U : ValuationSubring L, U.ValueGroup}
    (h_gamma_nonneg : ∀ U, γ U ≠ 0) {ι : Type} {x : ι → S} {ρ : S} {w c : ℕ} (h : ∀ b ∈ span_of_images k x ^ (c + Fintype.card κ + 1), ρ * b ∈ φ '' {g | full_diophantine_data D w γ g.1}) :
    ∀ b ∈ bounded_growth_witness k (Δ ·) x * span_of_images k x ^ c, ρ * b ∈ φ '' {g | full_diophantine_data D (w + 1) γ g.1} := by
  have := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have := charZero_of_injective_algebraMap (algebraMap k S).injective
  have := charZero_of_injective_algebraMap (algebraMap k L).injective
  have eventually_nonempty_reduction : ∀ U : ValuationSubring L, derivation_on_ideal_derivation_extension_algebraic Ω U → Over k U := fun U d c => IsScalarTower.algebraMap_apply k Ω L c ▸ d.2 _
  refine algebraic_identity_TEPQ _ ⟨⟨⟨φ '' {g | full_diophantine_data D (w + 1) γ g.1}, ?_⟩, 0, fun U _ => ⟨0, fun _ => zero_mem U, (map_zero _).trans_le zero_le⟩, map_zero φ⟩, ?_⟩ ?_ h
  · rintro _ _ ⟨a, p, rfl⟩ ⟨b, q, rfl⟩
    exact ⟨a + b, fun U d => ((height_function_diameter_properties_from_analyticity Ω L f.fg κ y D f U d).2.2 _ _ _ (p U d)).1 _ (q U d), map_add φ a b⟩
  · rintro a _ ⟨b, q, rfl⟩
    exact ⟨⟨_, (cs a).1⟩ * b, fun U d => bound_integral_scaling (q U d) (eventually_nonempty_reduction U d a), by rw [map_mul, (cs a).2, Algebra.smul_def]⟩
  rintro _ ⟨g₁, G₁, rfl⟩ ξ H
  choose g G hg using H
  generalize hz : Sum.elim (algebraMap Ω L ∘ t) y = z at monomial_weight
  have derivation_pair_in_closure : ∀ j, z (.inl j) = algebraMap Ω L (t j) := fun _ => hz ▸ rfl
  obtain ⟨-, entry_in_O, ⟨π, un⟩, up, -, reduction_mod_W⟩ := valuation_extension_property_instance k L fg _ O z _ monomial_weight
  obtain ⟨D₀, f₀⟩ := (lifted_char_poly_eval k L fg _ z monomial_weight.1).1.exists
  obtain ⟨E, lift_to_zmod_p_pow⟩ := (lifted_char_poly_eval k L fg _ _ (up π un).1).1.exists
  obtain ⟨eisenstein_lambert_series, multilinear_expansion_multilinear_expansion_and_weighted_bounds_2⟩ := (lifted_char_poly_eval k L fg _ z monomial_weight.1).2 _ E lift_to_zmod_p_pow
  obtain ⟨v, fatou_component⟩ : ∃ v : {j : τ ⊕ κ // j ≠ .inl i} → S, ∀ j, reduction_structure_residue_map_module_structure φ (z j.1) (v j) := ⟨_, fun j => ⟨entry_in_O j.1, rfl⟩⟩
  obtain ⟨element_of_S_j, tb⟩ := reduction_mod_W S φ v value_group_s lo cs fatou_component
  obtain ⟨Γ, h_lifted_char_poly⟩ := (lifted_char_poly_eval k S element_of_S_j _ v tb).1.exists
  obtain ⟨⟨e, e0, ε⟩, log_cubed_bound⟩ := log k L fg _ z D₀ f₀ O _ π E monomial_weight un lift_to_zmod_p_pow
  obtain ⟨r1, r2⟩ := rel k Ω L _ κ z D₀ D .inr f₀ (hz ▸ f) (Sum.forall.2 ⟨fun j _ => ⟨_, (derivation_pair_in_closure j).symm⟩, fun a n => (n ⟨a, rfl⟩).elim⟩)
  let n : κ ↪ {j : τ ⊕ κ // j ≠ .inl i} := ⟨fun a => ⟨.inr a, Sum.inr_ne_inl⟩, fun _ _ q => Sum.inr_injective (congrArg Subtype.val q)⟩
  have mv_poly_add_coeff : ∀ P : {j : τ ⊕ κ // j ≠ .inl i} → Prop, (∀ j q, P ⟨.inl j, q⟩) → ∀ j ∉ range n, P j := fun P p =>
    Subtype.forall.2 (Sum.forall.2 ⟨fun j q _ => p j q, fun a _ q => (q ⟨a, rfl⟩).elim⟩)
  have valuation_span_power_height_bound : v ∘ n = y' := funext fun a => by
    subst hz
    exact (fatou_component (n a)).2.symm.trans (hy a).2
  have real_inequality_convexity := (rel k _ S _ κ v Γ Δ n h_lifted_char_poly (valuation_span_power_height_bound ▸ f') (mv_poly_add_coeff _ fun j q => ⟨⟨_, subset_adjoin k _ ⟨⟨j, fun p => q (congrArg _ p)⟩, rfl⟩⟩, by
    subst hz
    exact (hs _).2.symm.trans (fatou_component ⟨.inl j, q⟩).2⟩)).1
  have slice_by_bool : reduction_structure_residue_map_module_structure φ (derivative_matrix_determinant (D ·) fun o => (g o).1) ((φ g₁ * ∏ a, ξ a) ^ (Fintype.card κ + 1) * wronskian_det_derivation_valuation_bounds_6 Δ ξ) := wronskian_scaling_wronskian_bound_scaling_valuation (D := Δ) _ ξ ▸ reduction_structure_residue_map_module_structure.det
    (Option.forall.2 ⟨fun o => ⟨_, hg o⟩, fun a o => show reduction_structure_residue_map_module_structure φ (D a (g o).1) (Δ a _) from r1 a (g o).1 ▸ (log_cubed_bound S φ v Γ lo cs fatou_component h_lifted_char_poly (n a) (g o)).imp fun _ q =>
      q.trans ((real_inequality_convexity a _).trans (congrArg _ (hg o)))⟩)
  obtain ⟨T, T', b, hT, box_power, box_scalar_multiple⟩ : ∃ (T : Ω) (T' : S) (b : _ → S), reduction_structure_residue_map_module_structure φ (algebraMap Ω L T) T' ∧ ∏ j, b j = T' * ∏ a, ξ a ∧ wronskian_det_derivation_valuation_bounds_6 Γ b = wronskian_det_derivation_valuation_bounds_6 Δ ξ := by
    refine ⟨∏ j : {j : τ ⊕ κ // j ≠ .inl i}, Sum.elim t (fun _ => 1) j.1, _, fun j => Sum.elim (fun _ => v j) (fun _ => (1 : S)) j.1 * Sum.elim (fun _ => (1 : S)) ξ j.1,
      ?_, Finset.prod_mul_distrib.trans (congrArg _
      (Fintype.prod_of_injective n n.2 _ _ (mv_poly_add_coeff _ fun _ _ => rfl) fun _ => rfl).symm), (component_eval_map n _ fun a => mv_poly_add_coeff _ fun j q => ?_).trans
        (congrArg _ (Matrix.ext fun a a' => (real_inequality_convexity a _).trans (congrArg _ (one_mul _))))⟩
    · rw [map_prod]
      exact reduction_structure_residue_map_module_structure.finset_prod_x (Subtype.forall.2 (Sum.forall.2 ⟨fun j q => show reduction_structure_residue_map_module_structure φ (algebraMap Ω L (t j)) _ from derivation_pair_in_closure j ▸ fatou_component ⟨.inl j, q⟩,
        fun a _ => show reduction_structure_residue_map_module_structure φ (algebraMap Ω L 1) 1 from (map_one (algebraMap Ω L)).symm ▸ reduction_structure_residue_map_module_structure.one_2⟩))
    · exact (congrArg (Γ a) (mul_one _)).trans (h_lifted_char_poly.dual a _)
  have C_times_plus_T_pow : (e : S) ≠ 0 := Nat.cast_ne_zero.2 e0.ne'
  have re := (reduction_structure_residue_map_module_structure.equiv_refl_nat (φ := φ) e).of_target ε
  have t0 := monomial_weight.1.1.ne_zero (.inl i)
  rw [derivation_pair_in_closure] at re t0
  have h_update_self := Function.update_self (β := fun _ => L) (.inl i) π z
  obtain ⟨m, hm, am⟩ := local_hom_preserves_valuation _ E v Γ lift_to_zmod_p_pow (up π un) (h_update_self.symm ▸ un) (fun j => (Function.update_of_ne j.2 π z).symm ▸ fatou_component j) h_lifted_char_poly (algebraMap Ω L T * (g none).1)
    (wronskian_det_derivation_valuation_bounds_6 E z * algebraMap Ω L ((e : Ω)⁻¹ * T ^ (Fintype.card κ + 1) / t i) * ((derivative_matrix_determinant (D ·) fun o => (g o).1) * g₁.1)) (φ g₁) b (Fintype.card κ + 1)
    (by
      convert hT.mul ⟨_, hg none⟩ using 1
      rw [box_power, Option.elim_none]
      ring) (by
      convert (((reduction_structure_residue_map_module_structure.equiv_refl_nat e).inv_2 C_times_plus_T_pow).mul re).mul ((hT.pow (Fintype.card κ + 1)).mul (slice_by_bool.mul ⟨g₁.2, rfl⟩)) using 1
      · rw [h_update_self, map_div₀, map_mul, map_inv₀, map_natCast, map_pow]
        ring
      · rw [box_power, box_scalar_multiple, inv_mul_cancel₀ C_times_plus_T_pow]
        ring)
  rw [h_update_self, box_scalar_multiple] at hm
  have q : reduction_structure_residue_map_module_structure φ ((wronskian_det_derivation_valuation_bounds_6 E z)⁻¹ * algebraMap Ω L (e * t i) * m) (φ g₁ * wronskian_det_derivation_valuation_bounds_6 Δ ξ) := by
    convert ((reduction_structure_residue_map_module_structure.equiv_refl_nat e).mul (re.inv_2 C_times_plus_T_pow)).mul hm using 1
    · rw [map_mul, map_natCast]
      have := un.1
      field_simp
    · rw [mul_inv_cancel₀ C_times_plus_T_pow, one_mul]
  refine ⟨⟨_, q.1⟩, fun U d => ?_, q.2⟩
  obtain ⟨β, hβ⟩ := U.valuation_surjective (γ U)
  have ring_int_embedding := (Valuation.ne_zero_iff U.valuation).2 eisenstein_lambert_series
  have l : ∀ a, U.valuation (algebraMap Ω L a) ≤ 1 := fun a => (U.valuation_le_one_iff _).2 (d.2 a)
  have eβ : U.valuation (β / wronskian_det_derivation_valuation_bounds_6 E z ^ w) * U.valuation (wronskian_det_derivation_valuation_bounds_6 E z) ^ w = γ U := by rw [map_div₀, map_pow, hβ, div_mul_cancel₀ _ (pow_ne_zero _ ring_int_embedding)]
  have A := am U ⟨d.1, eventually_nonempty_reduction U d⟩ w (β / wronskian_det_derivation_valuation_bounds_6 E z ^ w) (div_ne_zero ((Valuation.ne_zero_iff _).1 (hβ.trans_ne (h_gamma_nonneg U))) (pow_ne_zero _ eisenstein_lambert_series))
  rw [bound_jacobian_scaling (multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 D₀ f₀), bound_jacobian_scaling (multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 D₀ f₀), bound_jacobian_scaling (multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 D₀ f₀), r2 U d, r2 U d, r2 U d, pow_succ _ w, pow_succ _ (_ * w), pow_mul', ← mul_assoc (U.valuation _ ^ _), ← mul_assoc (U.valuation _), ← mul_pow, eβ,
    Nat.succ_mul, add_right_comm] at A
  refine bound_scaling (A (bound_integral_scaling (G none U d) (d.2 T)) (bound_scaling (((height_function_diameter_properties_from_analyticity Ω L f.fg κ y D f U d).2.2 _ _ _ (bound_wronskian height_function_diameter_properties_from_analyticity f d fun o => G o U d)).2.1 _ _ _ (G₁ U d)) _ ?_)) _ ?_
  · rw [← pow_succ, mul_comm, map_mul]
    exact mul_le_mul_right (mul_le_of_le_one_right' (l _)) _
  · rw [map_mul, map_inv₀, mul_right_comm, mul_comm (γ U), inv_mul_cancel_left₀ ring_int_embedding]
    exact mul_le_of_le_one_right' (l _)

end derivation_approximation_framework.dvr_transcendence_basis_embedding.field_lifting_and_implicit_function
