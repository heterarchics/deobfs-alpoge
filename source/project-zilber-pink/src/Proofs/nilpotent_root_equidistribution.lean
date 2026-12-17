import Proofs.unit_subgroup_integral_bounds
import Proofs.orthogonal_unitary_embedding
import Proofs.submodule_orthogonality_transcendence
import Proofs.ad_map_centralizer

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.M
open Matrix Filter Topology almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.E almost_complex_lattice_automorphic.E.p_adic_complete_regular RealInnerProductSpace IsUltrametricDist
open W (height_growth_structure over_morphism_component_properties)
variable {D : data_bundle_almost_complex_lattice_automorphic} {r : ℕ} [hr : Fact r.Prime]

structure triangular_group_structure {G : Type} [Group G] [TopologicalSpace G] (x : Fin 3 → Fin 3 → ℚ_[r] → G) : Prop where
  matrix_entry_bound_conjTranspose : ∀ i j, i ≠ j → Continuous (x i j) ∧ x i j 0 = 1 ∧ ∀ a b, x i j (a + b) = x i j a * x i j b
  mapped_G_satisfies_condition : ∀ i j k, i ≠ j ∧ k ≠ i ∧ k ≠ j → ∀ a b, x i j a * x j k b = x j k b * x i j a * x i k (a * b) ∧
    Commute (x i k a) (x i j b) ∧ Commute (x i k a) (x j k b)
theorem lie_algebra_basis_extension {Z} (T : irreducible_triple_structure D Z) (G : Subgroup (GL (Fin D.n) ℚ_[r])) (m : ∀ Y (n : IsNilpotent (ad D.L _ Y)) t, exp_to_GL n t ∈ G) :
    ∃ x : Fin 3 → Fin 3 → ℚ_[r] → G, triangular_group_structure x ∧ ∀ i j (d : i ≠ j) t, (x i j t).1 = exp_to_GL (T.multiplicative_map_preserves_nilpotent d) t := by
  obtain ⟨x, h⟩ : ∃ x : Fin 3 → Fin 3 → ℚ_[r] → G, ∀ i j (d : i ≠ j) t, x i j t = ⟨exp_to_GL (T.multiplicative_map_preserves_nilpotent d) t, m _ _ t⟩ :=
    ⟨fun i j t => if d : i ≠ j then ⟨exp_to_GL (T.multiplicative_map_preserves_nilpotent d) t, m _ _ t⟩ else 1, fun i j d t => dif_pos d⟩
  have c0 : ∀ {A B : vec_2 D.n ℚ_[r]}, ad D.L _ A *ᵥ B = 0 → ∀ a b : ℚ_[r], Commute (ad D.L _ (a • A)) (ad D.L _ (b • B)) := fun e a b =>
    sub_eq_zero.1 (by rw [← ad_antisymmetry_lie_algebra_adjoint_properties, ad_smul_linear_bilinear_symplectic_bounds a, smul_mulVec, mulVec_smul, e, smul_zero, smul_zero, ad_zero_simultaneous_diagonalization_lie])
  have c1 : ∀ {i j k l} (d : i ≠ j) (d' : k ≠ l), ad D.L _ (Z i j) *ᵥ Z k l = 0 → ∀ a b, Commute (x i j a) (x k l b) := fun d d' e a b => by
    rw [h _ _ d, h _ _ d']
    exact Subtype.ext (Units.ext (aeval_intertwining (aeval_intertwining (c0 e a b).symm.eq (scalar_nilpotent_ad (T.multiplicative_map_preserves_nilpotent d) a) (scalar_nilpotent_ad (T.multiplicative_map_preserves_nilpotent d) a)).symm
      (scalar_nilpotent_ad (T.multiplicative_map_preserves_nilpotent d') b) (scalar_nilpotent_ad (T.multiplicative_map_preserves_nilpotent d') b)))
  refine ⟨x, ⟨fun i j d => ?_, fun i j k ⟨d, p, q⟩ a b => ?_⟩, fun i j d t => by rw [h i j d]⟩
  · rw [funext (h i j d)]
    exact ⟨(exp_to_GL_continuous (T.multiplicative_map_preserves_nilpotent d)).1.subtype_mk _, Subtype.ext (exp_to_GL_continuous (T.multiplicative_map_preserves_nilpotent d)).2, fun a b => Subtype.ext (Units.ext (show root_group_element D _ = root_group_element D _ * root_group_element D _ by
      rw [root_group_element, add_smul, ad_additive_adjoint_structure_constants]
      exact IsNilpotent.exp_add_of_commute (c0 (ad_self_zero _) a b) (scalar_nilpotent_ad (T.multiplicative_map_preserves_nilpotent d) a) (scalar_nilpotent_ad (T.multiplicative_map_preserves_nilpotent d) b)))⟩
  obtain ⟨-, e1, e2⟩ := (T.rel i k p.symm).2 j d.symm q.symm
  refine ⟨?_, c1 p.symm d e1 a b, c1 p.symm q.symm e2 a b⟩
  rw [h _ _ d, h _ _ q.symm, h _ _ p.symm]
  exact Subtype.ext (Units.ext (baker_campbell_householder (scalar_nilpotent_ad (T.multiplicative_map_preserves_nilpotent d) a) (scalar_nilpotent_ad (T.multiplicative_map_preserves_nilpotent q.symm) b) (by
    rw [← ad_antisymmetry_lie_algebra_adjoint_properties, ad_smul_linear_bilinear_symplectic_bounds a, smul_mulVec, mulVec_smul, smul_smul, show ad D.L _ (Z i j) *ᵥ Z j k = _ from ((T.rel i j d).2 k p q).1])
    (c0 e1 _ a) (c0 e2 _ b)))
section
variable {G : Type} [Group G] [TopologicalSpace G] {x : Fin 3 → Fin 3 → ℚ_[r] → G} (h : triangular_group_structure x)
include h
theorem triangular_group_structure.action_preserves_membership {i j} (d : i ≠ j) (a) : (x i j a)⁻¹ = x i j (-a) :=
  inv_eq_of_mul_eq_one_right (by rw [← (h.matrix_entry_bound_conjTranspose i j d).2.2, add_neg_cancel, (h.matrix_entry_bound_conjTranspose i j d).2.1])
theorem triangular_group_structure.ultralimit {i j} (d : i ≠ j) (a) : Tendsto (fun m : ℕ => x i j a ^ r ^ m) atTop (𝓝 1) := by
  have : ∀ N : ℕ, x i j (N * a) = x i j a ^ N := fun N => by
    induction N with
    | zero => simp [(h.matrix_entry_bound_conjTranspose i j d).2.1]
    | succ N ih => rw [Nat.cast_succ, add_one_mul, (h.matrix_entry_bound_conjTranspose i j d).2.2, ih, pow_succ]
  simp only [← this, Nat.cast_pow, ← (h.matrix_entry_bound_conjTranspose i j d).2.1]
  exact ((h.matrix_entry_bound_conjTranspose i j d).1.tendsto 0).comp (zero_mul a ▸ l_pow_tendsto_zero.mul_const a)
theorem triangular_group_structure.product_sum_eval {g k : G} (a : g ∈ Subgroup.zpowers (x 2 0 (r : ℚ_[r])⁻¹)) (b : k ∈ Subgroup.closure {x 0 1 1, x 1 2 1}) :
    (∃ t, ‖t‖ ≤ r ∧ g = x 2 0 t) ∧ ∃ a b c, (‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ ‖c‖ ≤ 1) ∧ k = x 0 1 a * x 1 2 b * x 0 2 c := by
  have u : ∀ {a b : ℚ_[r]} {c : ℝ}, ‖a‖ ≤ c → ‖b‖ ≤ c → ‖a + b‖ ≤ c := fun a b => (norm_add_le_max _ _).trans (max_le a b)
  have ad := fun i j d => (h.matrix_entry_bound_conjTranspose i j d).2.2
  refine ⟨(Subgroup.zpowers_le (H := ⟨⟨⟨{g | ∃ t : ℚ_[r], ‖t‖ ≤ r ∧ g = x 2 0 t}, fun ⟨s, a, e⟩ ⟨t, b, f⟩ =>
    ⟨s + t, u a b, by rw [e, f, ad 2 0 (by decide)]⟩⟩, 0, by simp, (h.matrix_entry_bound_conjTranspose 2 0 (by decide)).2.1.symm⟩, fun ⟨s, a, e⟩ =>
      ⟨-s, by rwa [norm_neg], by rw [e, h.action_preserves_membership (by decide)]⟩⟩)).2 ⟨_, by simp, rfl⟩ a, ?_⟩
  have st : ∀ s : ℚ_[r], ‖s‖ ≤ 1 → ∀ g, g = x 0 1 s ∨ g = x 1 2 s → ∀ k, (∃ a b c, (‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ ‖c‖ ≤ 1) ∧
      k = x 0 1 a * x 1 2 b * x 0 2 c) → ∃ a b c, (‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ ‖c‖ ≤ 1) ∧ g * k = x 0 1 a * x 1 2 b * x 0 2 c := by
    rintro s n _ (rfl | rfl) _ ⟨a, b, c, ⟨p, q, w⟩, rfl⟩
    · exact ⟨s + a, b, c, ⟨u n p, q, w⟩, by simp only [ad 0 1 (by decide), mul_assoc]⟩
    refine ⟨a, s + b, -(a * s) + c, ⟨p, u n q, u (by rw [norm_neg, norm_mul]; exact mul_le_one₀ p (norm_nonneg _) n) w⟩, ?_⟩
    rw [ad 1 2 (by decide), ad 0 2 (by decide), ← h.action_preserves_membership (by decide), ← mul_assoc (x 0 1 a), (h.mapped_G_satisfies_condition 0 1 2 (by decide) a s).1,
      mul_assoc _ (x 0 2 _), (h.mapped_G_satisfies_condition 0 1 2 (by decide) _ b).2.2.eq]
    group
  induction b using Subgroup.closure_induction_left with
  | one => exact ⟨0, 0, 0, by simp, by simp [h.matrix_entry_bound_conjTranspose]⟩
  | mul_left g m k _ ih => exact st 1 (by simp) g m k ih
  | inv_mul_cancel g m k _ ih =>
    exact st (-1) (by simp) _ (m.imp (fun e => e ▸ h.action_preserves_membership (by decide) 1) fun e : g = _ => e ▸ h.action_preserves_membership (by decide) 1) k ih
end

theorem convex_combination_probabilistic_independence_bounds_3 (tau : main_approximation_property_padic_exponential_subring_norm) (matrix_eval_at_one : density_of_submonoid_orbit) (map_preserves_matrix : nilpotent_exp_approximation) (sp : W.irreducibility_and_nonzero D) (ackermann_growth_bound_theta_height_main_proofs : 16 ≤ r) {Z} (T : irreducible_triple_structure D Z) {ν : sq_matrix D.n ℚ_[r] → ℝ → Prop} {c : ℝ}
    (n1 : ν 1 1) (shift_two : ∀ g a k b, ν g a → ν k b → ν (g * k) (a * b)) (degree_triple : ∀ i j, i ≠ j → ∀ t : ℚ_[r], ‖t‖ ≤ r → ν (root_group_element D (t • Z i j)) c)
    {Δ : Type} [Group Δ] (a : Δ →* sq_matrix D.n ℚ) (ha : ∀ α, α ∈ submodule_extension_structure D r 3 ↔ ∃ δ, a δ = α) (R : structure_lt_m Δ)
    (submatrix_2 : Dense {v | ∃ j, R.stabilizer_of_coloring {δ | ∃ γ ∈ D.tag_of (3 * r ^ j), map_int_to_rat γ = a δ} v}) {u v e : R.H} (e1 : R.stabilizer_of_coloring Set.univ e) (e2 : ‖e‖ = 1)
    (eg : ∀ w j, R.stabilizer_of_coloring {δ | ∃ γ ∈ D.tag_of (3 * r ^ j), map_int_to_rat γ = a δ} w → height_growth_structure D ⊆ closure (over_morphism_component_properties '' (a '' {δ | R.π δ w = w})) → ⟪w, u⟫ = ⟪w, v⟫)
    {j : ℕ} (lt : ‖u‖ * ‖v‖ < 2 ^ j * ⟪u, e⟫ ^ 2) : ∃ δ g, ⟪R.π δ u, v⟫ ≠ 0 ∧ ν g ((c ^ 4) ^ (j + 1)) ∧ ‖theta_linear_map (a δ) - g‖ < 1 := by
  have minimum_exponential_sum_implies_zero_derivative : 3 < r := by omega
  obtain ⟨p, hp⟩ : ∃ p : Δ →* GL (Fin D.n) ℚ_[r], ∀ δ, (p δ).1 = theta_linear_map (a δ) := ⟨((le_pow_base_bound ℚ_[r]).toMonoidHom.comp a).toHomUnits, fun _ => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Subgroup (GL (Fin D.n) ℚ_[r]), (G : Set _) = closure (Set.range p) := ⟨p.range.topologicalClosure, rfl⟩
  have cG : IsClosed (G : Set (GL (Fin D.n) ℚ_[r])) := hG ▸ isClosed_closure
  have g_elem_2 : ∀ Y (n : IsNilpotent (ad D.L _ Y)) t, exp_to_GL n t ∈ G := fun Y n t => hG.ge
    ((Units.isOpenEmbedding_val.isInducing.closure_eq_preimage_closure_image _).ge (Metric.mem_closure_iff.2 fun ε e => by
      obtain ⟨α, m, d⟩ := map_preserves_matrix D r 3 _ (weight_decomposition_proximity.padic_centralizer_bound.implies_E sp) three_pos ((Nat.coprime_primes Nat.prime_three hr.1).2 minimum_exponential_sum_implies_zero_derivative.ne) (scalar_nilpotent_ad n t) ε e
      obtain ⟨δ, rfl⟩ := (ha α).1 m
      exact ⟨_, ⟨_, ⟨δ, rfl⟩, hp δ⟩, by rw [dist_comm, dist_eq_norm]; exact (matrix_norm_lt_iff_entries_lt e).2 d⟩))
  obtain ⟨q, hq⟩ : ∃ q : Δ →* G, ∀ δ, (q δ).1 = p δ := ⟨p.codRestrict G fun δ => hG.ge (subset_closure ⟨δ, rfl⟩), fun _ => rfl⟩
  have dq : DenseRange q := Subtype.dense_iff.2 (hG.le.trans (closure_mono (by rintro _ ⟨δ, rfl⟩; exact ⟨_, ⟨δ, rfl⟩, hq δ⟩)))
  have matrix_map_subtype : Continuous fun g : G => g.1.1 := Units.continuous_val.comp continuous_subtype_val
  replace submatrix_2 : Dense {v | ∃ O, IsOpen O ∧ 1 ∈ O ∧ R.stabilizer_of_coloring (q ⁻¹' O) v} := submatrix_2.mono fun w h => h.elim fun j f =>
    ⟨_, isOpen_lt (matrix_map_subtype.sub continuous_const).norm continuous_const, show ‖(1 : sq_matrix D.n ℚ_[r]) - 1‖ < ‖(r : ℚ_[r])‖ ^ j by
      rw [sub_self, norm_zero]; exact pow_pos height_zero_real j, fun δ m => f δ (norm_bound_implies_existence minimum_exponential_sum_implies_zero_derivative ((ha _).2 ⟨δ, rfl⟩) (by rw [← hp, ← hq]; exact m))⟩
  obtain ⟨π, p1, p2⟩ := vanishing_set_closure Δ G q R dq (submatrix_2.mono fun w h => h.imp fun O o => ⟨o.1.mem_nhds o.2.1, o.2.2⟩)
  obtain ⟨x, hx, ex⟩ := lie_algebra_basis_extension T G g_elem_2
  obtain ⟨y, hy⟩ : ∃ y, y = ![x 0 1 1, x 1 2 1, x 2 0 (r : ℚ_[r])⁻¹] := ⟨_, rfl⟩
  obtain ⟨u₀, f_i_nonzero, approx_zero_diophantine_approximation_main_3⟩ : ∃ u₀, (∀ i, π (y i) u₀ = u₀) ∧ ∀ w, (∀ i, π (y i) w = w) → ⟪w, u - u₀⟫ = 0 := by
    obtain ⟨P, hP⟩ := W.split ⟨⟨⟨{w | ∀ i, π (y i) w = w}, fun a b i => by rw [map_add, a i, b i]⟩, fun i => map_zero _⟩,
      fun c w a i => by rw [map_smul, a i]⟩ (show IsClosed {w | ∀ i, π (y i) w = w} from
        Set.setOf_forall _ ▸ isClosed_iInter fun i => isClosed_eq (π (y i)).continuous continuous_id)
    exact ⟨P u, hP u⟩
  obtain ⟨S, hS⟩ : ∃ S : Subgroup G, ∀ g, g ∈ S ↔ π g u₀ = u₀ :=
    ⟨⟨⟨⟨{g | π g u₀ = u₀}, fun {g _} a b => by rw [Set.mem_setOf_eq, map_mul]; exact (congrArg (π g) b).trans a⟩, by simp⟩,
      fun {g} a => by rw [Set.mem_setOf_eq, map_inv]; exact (π g).symm_apply_eq.2 (Eq.symm a)⟩, fun _ => Iff.rfl⟩
  have cS : IsClosed (S : Set G) := Set.ext hS ▸ isClosed_eq (p2 u₀).1 continuous_const
  have nonconstant_ideal : ∀ δ, (∃ g ∈ S.map G.subtype, g.1 = theta_linear_map (a δ)) → R.π δ u₀ = u₀ := by
    rintro δ ⟨_, ⟨g, m, rfl⟩, e⟩
    rw [← p1, show q δ = g from Subtype.ext (Units.ext (by rw [hq, hp]; exact e.symm))]
    exact (hS g).1 m
  have truncated_a_prime : ∀ i j t, i ≠ j → x i j t ∈ S := (gen G r).1 x S cS (fun i j d => ⟨(hx.matrix_entry_bound_conjTranspose i j d).1, fun a b => ⟨(hx.matrix_entry_bound_conjTranspose i j d).2.2 a b,
    fun k p q => by
      have c := hx.mapped_G_satisfies_condition i j k ⟨d, p, q⟩
      rw [(c a b).1, ← ((c _ b).2.2.mul_right (c _ a).2.1).eq]; group⟩⟩)
    ((hS _).2 (by subst hy; exact f_i_nonzero 0)) ((hS _).2 (by subst hy; exact f_i_nonzero 1)) ((hS _).2 (by subst hy; exact f_i_nonzero 2))
  obtain ⟨⟨i, g1⟩, g2⟩ := main_closure_approximation tau matrix_eval_at_one D r (S.map G.subtype) sp minimum_exponential_sum_implies_zero_derivative T (cG.isClosedEmbedding_subtypeVal.isClosedMap _ cS)
    (fun i j d t => ⟨_, truncated_a_prime i j t d, ex i j d t⟩) (by
      rintro _ ⟨s, m, rfl⟩ Y n t
      exact ⟨⟨_, g_elem_2 Y n 1⟩, (hS _).2 ((gen G r).2 ⟨R.H, π⟩ u₀ s _ (p2 u₀).1 ((hS s).1 m) (tendsto_subtype_rng.2 t)), rfl⟩)
  have matrix_right_inverse : ⟪u₀, u⟫ = ⟪u₀, v⟫ := eg u₀ i (fun δ h => h.elim fun γ m => nonconstant_ideal δ (m.2 ▸ g1 γ m.1)) (g2.trans (closure_mono (Set.image_mono
    fun α m => ((ha α).1 m.1).elim fun δ e => ⟨δ, nonconstant_ideal δ (by rw [e]; exact m.2), e⟩)))
  have matrix_left_inverse : ⟪u, e⟫ ^ 2 ≤ |⟪u₀, v⟫| := by
    have a := approx_zero_diophantine_approximation_main_3 u₀ f_i_nonzero
    have b := approx_zero_diophantine_approximation_main_3 e fun i => (p2 e).2 _ isOpen_univ e1 _ trivial
    rw [inner_sub_right, sub_eq_zero] at a b
    rw [← matrix_right_inverse, a, real_inner_comm, b, real_inner_self_eq_norm_sq, abs_pow]
    exact sq_le_sq.2 (by simpa [e2] using abs_real_inner_le_norm e u₀)
  have mk_derivative_from_leibniz : ∀ i j t, i ≠ j → Dense {w | ∃ m, π (x i j t ^ r ^ m) w = w} := fun i j t d => submatrix_2.mono fun w h => h.elim fun O o =>
    ((hx.ultralimit d t).eventually (o.1.mem_nhds o.2.1)).exists.imp fun _ => (p2 w).2 O o.1 o.2.2 _
  have unit_shift_lemma := fun i j k d a b => And.intro (hx.mapped_G_satisfies_condition i j k d a b).1 (And.intro (hx.mapped_G_satisfies_condition i j k d (a * b) a).2.1
    (And.intro (hx.mapped_G_satisfies_condition i j k d (a * b) b).2.2 (mk_derivative_from_leibniz i k (a * b) d.2.1.symm)))
  obtain ⟨s, s1, s2, cancellation_mod_three⟩ := val_power_bound G ⟨R.H, π⟩ y ![x 0 2 (1 * 1), x 1 0 (1 * (r : ℚ_[r])⁻¹), x 2 1 ((r : ℚ_[r])⁻¹ * 1)] r j u v u₀ hr.1 ackermann_growth_bound_theta_height_main_proofs
    (fun i => by
      subst hy
      fin_cases i
      exacts [unit_shift_lemma 0 1 2 (by decide) _ _, unit_shift_lemma 1 2 0 (by decide) _ _, unit_shift_lemma 2 0 1 (by decide) _ _])
    (Set.forall_mem_range.2 f_i_nonzero) (fun w f => (real_inner_comm _ _).trans (approx_zero_diophantine_approximation_main_3 w (Set.forall_mem_range.1 f)))
    (lt.trans_le (mul_le_mul_of_nonneg_left matrix_left_inverse (by positivity)))
  have sz : ν (s.map fun p : G × G => p.1 * p.2).prod.1.1 ((c ^ 4) ^ s.length) := by
    clear s1 cancellation_mod_three
    subst hy
    have r1 : (1 : ℝ) ≤ r := by exact_mod_cast hr.1.pos
    have square_cubic_bound : ∀ i j, i ≠ j → ∀ t : ℚ_[r], ‖t‖ ≤ r → ν (x i j t).1.1 c := fun i j d t m => by rw [ex i j d]; exact degree_triple i j d t m
    induction s with
    | nil => exact n1
    | cons b s ih =>
      obtain ⟨⟨m1, double_poly_map⟩, ad_J_is_idempotent_cubed⟩ := List.forall_mem_cons.1 s2
      obtain ⟨⟨t, a1, a2⟩, a, b', c', ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩, block_matrix_assembly⟩ := hx.product_sum_eval m1 double_poly_map
      rw [List.map_cons, List.prod_cons, List.length_cons, a2, block_matrix_assembly, show (c ^ 4) ^ (s.length + 1) = c * (c * c * c) * (c ^ 4) ^ s.length by ring]
      exact shift_two _ _ _ _ (shift_two _ _ _ _ (square_cubic_bound 2 0 (by decide) t a1) (shift_two _ _ _ _ (shift_two _ _ _ _ (square_cubic_bound 0 1 (by decide) a (bound_iterated.trans r1))
        (square_cubic_bound 1 2 (by decide) b' (k_leq_R_bound.trans r1))) (square_cubic_bound 0 2 (by decide) c' (card_le_two_pow_T.trans r1)))) (ih ad_J_is_idempotent_cubed)
  generalize (s.map fun p : G × G => p.1 * p.2).prod = w at cancellation_mod_three sz
  obtain ⟨δ, d1, d2⟩ := dq.exists_mem_open ((isOpen_ne_fun ((p2 u).1.inner (continuous_const (y := v))) (continuous_const (y := 0))).inter
    (isOpen_lt (matrix_map_subtype.sub (continuous_const (y := w.1.1))).norm (continuous_const (y := 1)))) ⟨w, cancellation_mod_three, by simp⟩
  exact ⟨δ, _, p1 δ ▸ d1, s1 ▸ sz, by rw [← hp, ← hq]; exact d2⟩

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.M
