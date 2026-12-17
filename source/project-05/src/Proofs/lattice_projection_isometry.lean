import Proofs.lattice_dual_pairing
import Proofs.periodic_quadratic_forms

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix

variable {g c : ℕ}

structure projection_onto_lattice (Ω : Matrix (Fin g) (Fin g) ℂ) (e : phase_space_pair (Fin g) →ₗ[ℝ] phase_space_pair
    (Fin g)) : Prop where
  linear : ∃ N : Matrix (Fin g) (Fin g) ℂ, ∀ a, shifted_momentum Ω (e a) = N *ᵥ shifted_momentum Ω a
  adjoint : ∀ a b, symplectic_form_gaussian_sum_identities (e a) b = symplectic_form_gaussian_sum_identities a (e b)
  idempotent : ∀ a, e (e a) = e a

structure isometry_embedding_x (Ω : Matrix (Fin g) (Fin g) ℂ) (Ω' : Matrix (Fin c) (Fin c) ℂ)
    (T : phase_space_pair (Fin c) →ₗ[ℝ] phase_space_pair (Fin g)) :
    Prop where
  symmetric_implies : valid_kahler_potential Ω'
  linear : ∃ A : Matrix (Fin g) (Fin c) ℂ, ∀ a, shifted_momentum Ω (T a) = A *ᵥ shifted_momentum Ω' a
  form : ∀ a b, symplectic_form_gaussian_sum_identities (T a) (T b) = symplectic_form_gaussian_sum_identities a b
  integral : ∀ a l, T a = cast_integer_to_real_pair l → ∃ l', a = cast_integer_to_real_pair l'

def integer_span_subgroup (g : ℕ) : AddSubgroup (phase_space_pair (Fin g)) :=
  (AddMonoidHom.mk' cast_integer_to_real_pair lattice_map_additive_gaussian_sum_identities).range

def dual_lattice (Λ : AddSubgroup (phase_space_pair (Fin g))) : AddSubgroup (phase_space_pair (Fin g)) where
  carrier := {b | lattice_pairing_integer_def Λ b}
  add_mem' := lattice_pairing_integer_def.add
  zero_mem' _ _ := ⟨0, by simp [symplectic_form_gaussian_sum_identities]⟩
  neg_mem' h l hl := (h l hl).elim fun n e => ⟨-n, by rw [bilinear_neg_left, e, Int.cast_neg]⟩

def main_projection_statement : Prop :=
  ∀ (g N : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (H : AddSubgroup (phase_space_pair (Fin g)))
  (S : Set (phase_space_pair (Fin g) → ℂ)), valid_kahler_potential Ω → Even N → N ≠ 0 →
    (∀ F ∈ S, periodic_function_structure N Ω 1 F) → (∀ x, x ∈ H ↔ ∀ F ∈ S, F x = 0) →
  ∃ e, projection_onto_lattice Ω e ∧ (∀ x, e x ∈ H) ∧
    ∀ x ∈ H, ∃ l, (tower_exponent_bound_matrix_quadratic_forms g N ^ 2).factorial • (x - e x) = (N : ℝ) • cast_integer_to_real_pair l

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Filter Topology

variable {g c N q δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : phase_space_pair (Fin g) →ₗ[ℝ] phase_space_pair (Fin g)} {T : phase_space_pair (Fin c) →ₗ[ℝ] phase_space_pair
    (Fin g)} {Λ : AddSubgroup (phase_space_pair (Fin g))}

theorem structure_differentiable_at_zero.vanishing_under_complex_rotation_matrix_quadratic_forms_3 {k : ℝ} {F : phase_space_pair (Fin g) → ℂ} (hF : oscillatory_integrand_class Ω k F)
    {v w : phase_space_pair (Fin g)}
    (hw : shifted_momentum Ω w = Complex.I • shifted_momentum Ω v) (zero : ∀ t : ℝ, F (t • v) = 0) (t : ℝ) :
      F (t • w) = 0 := by
  obtain ⟨f, hf, h⟩ := hF
  have and_of_pred : AnalyticOnNhd ℂ (fun z : ℂ => f (z • shifted_momentum Ω v)) Set.univ := fun z _ =>
    (hf.comp (differentiable_id.smul_const _)).analyticAt z
  have real : ∀ s : ℝ, f ((s : ℂ) • shifted_momentum Ω v) = 0 := fun s => by
    have := zero s
    rw [h, bilinear_form_smul_gaussian_sum_identities] at this
    exact (mul_eq_zero.1 this).resolve_left (Complex.exp_ne_zero _)
  have lim : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin (f := fun s : ℝ => (s : ℂ))
      fun s hs => by simpa using hs
  have all := and_of_pred.eq_of_frequently_eq (g := fun _ => 0) analyticOnNhd_const
    (lim.frequently (Frequently.of_forall real))
  rw [h, bilinear_form_smul_gaussian_sum_identities, hw, smul_smul, congrFun all (t * Complex.I), mul_zero]

private theorem real_part_of_omega_map (a : phase_space_pair (Fin g)) (i : Fin g) :
    (shifted_momentum Ω a i).re = (Ω.map Complex.re *ᵥ a.1 + a.2) i := by
  simp [shifted_momentum, embed_real_to_complex_gaussian_sum_identities, mulVec, dotProduct]

private theorem imaginary_part_of_omega_map (a : phase_space_pair (Fin g)) (i : Fin g) :
    (shifted_momentum Ω a i).im = (Ω.map Complex.im *ᵥ a.1) i := by
  simp [shifted_momentum, embed_real_to_complex_gaussian_sum_identities, mulVec, dotProduct]

private theorem complex_rotation_component_relations {a b : phase_space_pair (Fin g)}
    (h : shifted_momentum Ω b = Complex.I • shifted_momentum Ω a) :
    Ω.map Complex.re *ᵥ b.1 + b.2 = -(Ω.map Complex.im *ᵥ a.1) ∧
      Ω.map Complex.im *ᵥ b.1 = Ω.map Complex.re *ᵥ a.1 + a.2 :=
  ⟨funext fun i => by rw [← real_part_of_omega_map, h, Pi.neg_apply, ← imaginary_part_of_omega_map]; simp,
    funext fun i => by rw [← imaginary_part_of_omega_map, h, ← real_part_of_omega_map]; simp⟩

private theorem bilinear_form_rotation_expansion (h : valid_kahler_potential Ω) {a b x y : phase_space_pair
    (Fin g)} (hb : shifted_momentum Ω b = Complex.I • shifted_momentum Ω a)
    (hy : shifted_momentum Ω y = Complex.I • shifted_momentum Ω x) :
    symplectic_form_gaussian_sum_identities b x = b.1 ⬝ᵥ Ω.map Complex.im *ᵥ y.1 + x.1 ⬝ᵥ Ω.map Complex.im *ᵥ a.1 := by
  have s : (Ω.map Complex.re *ᵥ b.1) ⬝ᵥ x.1 = b.1 ⬝ᵥ Ω.map Complex.re *ᵥ x.1 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (h.1.map _).eq]
  rw [symplectic_form_gaussian_sum_identities, (complex_rotation_component_relations hy).2, eq_sub_of_add_eq' (complex_rotation_component_relations hb).1,
    sub_dotProduct, neg_dotProduct, s,
    dotProduct_add, dotProduct_comm x.1]
  ring

private theorem bilinear_form_rotation_symmetry (h : valid_kahler_potential Ω) {a b x y : phase_space_pair
    (Fin g)} (hb : shifted_momentum Ω b = Complex.I • shifted_momentum Ω a)
    (hy : shifted_momentum Ω y = Complex.I • shifted_momentum Ω x) :
      symplectic_form_gaussian_sum_identities b x = symplectic_form_gaussian_sum_identities y a := by
  have s : ∀ u v : Fin g → ℝ, u ⬝ᵥ Ω.map Complex.im *ᵥ v = v ⬝ᵥ Ω.map Complex.im *ᵥ u :=
    fun u v => by
    rw [dotProduct_mulVec, ← mulVec_transpose, (h.1.map _).eq, dotProduct_comm]
  rw [bilinear_form_rotation_expansion h hb hy, bilinear_form_rotation_expansion h hy hb, s b.1,
    s x.1]

private theorem zero_form_implies_zero_vector (h : valid_kahler_potential Ω) {a b : phase_space_pair (Fin g)}
    (hb : shifted_momentum Ω b = Complex.I • shifted_momentum Ω a)
    (zero : symplectic_form_gaussian_sum_identities b a = 0) : a = 0 := by
  have nonneg : ∀ u : Fin g → ℝ, 0 ≤ u ⬝ᵥ Ω.map Complex.im *ᵥ u :=
    fun u => h.2.posSemidef.dotProduct_mulVec_nonneg u
  have eq : ∀ u : Fin g → ℝ, u ⬝ᵥ Ω.map Complex.im *ᵥ u ≤ 0 → u = 0 := fun u hu =>
    by_contra fun kernel_nonzero => (h.2.dotProduct_mulVec_pos kernel_nonzero).not_ge hu
  rw [bilinear_form_rotation_expansion h hb hb] at zero
  have h₁ := eq a.1 (by linarith [nonneg b.1])
  have h₂ := eq b.1 (by linarith [nonneg a.1])
  have h₃ := (complex_rotation_component_relations hb).2
  rw [h₁, h₂, mulVec_zero, mulVec_zero, zero_add] at h₃
  exact Prod.ext h₁ h₃.symm

private def bilinear_form_real_instance (g : ℕ) : LinearMap.BilinForm ℝ (phase_space_pair (Fin g)) :=
  LinearMap.mk₂ ℝ symplectic_form_gaussian_sum_identities symplectic_form_add_left_gaussian_sum_identities symplectic_form_smul_left_gaussian_sum_identities
    symplectic_form_add_right_gaussian_sum_identities symplectic_form_smul_right_gaussian_sum_identities

private theorem bilinear_form_instance_agrees (a b : phase_space_pair (Fin g)) : bilinear_form_real_instance g a b = symplectic_form_gaussian_sum_identities a b := rfl

theorem projection_onto_invariant_submodule (h : valid_kahler_potential Ω) (W : Submodule ℝ (phase_space_pair (Fin g)))
    (hW : ∀ v ∈ W, ∀ w, shifted_momentum Ω w = Complex.I • shifted_momentum Ω v → w ∈ W) :
      ∃ e, projection_onto_lattice Ω e ∧ ∀ x, e x = x ↔ x ∈ W := by
  obtain ⟨P, hP⟩ := h.hermitian_positive_definite_diagonalization
  have left_kernel_of_one_minus_eps : ∀ a, shifted_momentum Ω (P.symm (Complex.I • P a)) = Complex.I • shifted_momentum Ω a :=
    fun a => by
    rw [← hP, P.apply_symm_apply]
  have refl : (bilinear_form_real_instance g).IsRefl := fun a b hab => by
    rw [bilinear_form_instance_agrees] at hab ⊢
    rw [symplectic_form_antisymm, hab, neg_zero]
  have hc : IsCompl W ((bilinear_form_real_instance g).orthogonal W) :=
    LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate refl
      (LinearMap.BilinForm.Nondegenerate.ofSeparatingRight fun x hx =>
        Subtype.ext (zero_form_implies_zero_vector h (left_kernel_of_one_minus_eps x) (hx ⟨_, hW x x.2 _ (left_kernel_of_one_minus_eps x)⟩)))
  have upper_range_set_is_closed :
    ∀ y ∈ (bilinear_form_real_instance g).orthogonal W, P.symm (Complex.I • P y) ∈ (bilinear_form_real_instance g).orthogonal W :=
    fun y hy w hw => by
      rw [bilinear_form_instance_agrees, symplectic_form_antisymm, bilinear_form_rotation_symmetry h (left_kernel_of_one_minus_eps y) (left_kernel_of_one_minus_eps w),
        neg_eq_zero]
      exact hy _ (hW w hw _ (left_kernel_of_one_minus_eps w))
  obtain ⟨e, left, right⟩ : ∃ e : phase_space_pair (Fin g) →ₗ[ℝ] phase_space_pair (Fin g), (∀ x ∈ W, e x = x) ∧
      ∀ x ∈ (bilinear_form_real_instance g).orthogonal W, e x = 0 :=
    ⟨W.projection _ hc, fun x => Submodule.projection_apply_of_mem_left hc,
      fun x => Submodule.projection_apply_of_mem_right hc⟩
  have split : ∀ x, ∃ u ∈ W, ∃ v ∈ (bilinear_form_real_instance g).orthogonal W, u + v = x := fun x =>
    Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top)
  have mem : ∀ x, e x ∈ W := fun x => by
    obtain ⟨u, hu, v, boolean_component_weight, rfl⟩ := split x
    rwa [map_add, left u hu, right v boolean_component_weight, add_zero]
  have comm : ∀ z, P (e (P.symm (Complex.I • z))) = Complex.I • P (e (P.symm z)) := fun z => by
    obtain ⟨x, rfl⟩ := P.surjective z
    obtain ⟨u, hu, v, boolean_component_weight, rfl⟩ := split x
    rw [P.symm_apply_apply, map_add, smul_add, map_add, map_add, map_add e, left u hu, right v boolean_component_weight,
      left _ (hW u hu _ (left_kernel_of_one_minus_eps u)), right _ (upper_range_set_is_closed v boolean_component_weight), add_zero, add_zero, P.apply_symm_apply]
  let L : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ :=
    { toFun := fun z => P (e (P.symm z))
      map_add' := fun _ _ => by simp
      map_smul' := fun c z => by
        have parts : ∀ z : Fin g → ℂ, c • z = c.re • z + c.im • Complex.I • z := fun z => by
          conv_lhs => rw [← c.re_add_im, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
        rw [RingHom.id_apply, parts, parts, ← comm]
        simp }
  refine ⟨e, ⟨⟨LinearMap.toMatrix' L, fun a => ?_⟩, fun a b => ?_, fun a => left _ (mem a)⟩,
    fun x => ⟨fun hx => hx ▸ mem x, left x⟩⟩
  · rw [LinearMap.toMatrix'_mulVec, ← hP]
    simp [L]
  · obtain ⟨u, hu, v, boolean_component_weight, rfl⟩ := split a
    obtain ⟨u', hu', v', hv', rfl⟩ := split b
    rw [map_add, map_add, left u hu, right v boolean_component_weight, left u' hu', right v' hv', add_zero, add_zero,
      symplectic_form_add_left_gaussian_sum_identities,
      symplectic_form_add_right_gaussian_sum_identities, symplectic_form_antisymm u' v,
        show symplectic_form_gaussian_sum_identities u v' = 0 from hv' u hu, show symplectic_form_gaussian_sum_identities u' v = 0 from boolean_component_weight u' hu',
      neg_zero]

theorem projection_onto_lattice.idempotent_complement_idempotent (h : projection_onto_lattice Ω e) : projection_onto_lattice Ω (LinearMap.id - e) := by
  obtain ⟨A, hA⟩ := h.linear
  refine ⟨⟨1 - A, fun a => ?_⟩, fun a b => ?_, fun a => by simp [h.idempotent]⟩
  · rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_add_neg, bilinear_form_additive_gaussian_sum_identities, bilinear_form_neg, hA,
      sub_mulVec,
      one_mulVec, sub_eq_add_neg]
  · have := h.adjoint a b
    rw [← bilinear_form_instance_agrees, ← bilinear_form_instance_agrees] at this ⊢
    simp [this]

private theorem lattice_map_additive_matrix_quadratic_forms_3 (l l' : (Fin g → ℤ) × (Fin g → ℤ)) :
    cast_integer_to_real_pair (l - l') = cast_integer_to_real_pair l - cast_integer_to_real_pair l' := by
  ext <;> simp [cast_integer_to_real_pair]

private theorem scalar_multiple_in_neighborhood (w : phase_space_pair (Fin g)) {U : Set (phase_space_pair (Fin g))}
    (hU : U ∈ 𝓝 0) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ l, n • w - cast_integer_to_real_pair l ∈ U := by
  let F : ℕ → (Fin g → ℤ) × (Fin g → ℤ) := fun n => (fun i => ⌊(n • w).1 i⌋, fun i => ⌊(n • w).2 i⌋)
  have build_step_result : ∀ n, n • w - cast_integer_to_real_pair (F n) ∈ Metric.closedBall (0 : phase_space_pair (Fin g)) 1 :=
    fun n => by
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg zero_le_one,
      pi_norm_le_iff_of_nonneg zero_le_one]
    exact ⟨fun i => (Int.abs_fract.trans_lt (Int.fract_lt_one _)).le,
      fun i => (Int.abs_fract.trans_lt (Int.fract_lt_one _)).le⟩
  obtain ⟨x, -, φ, hφ, lim⟩ := (isCompact_closedBall (0 : phase_space_pair (Fin g)) 1).tendsto_subseq build_step_result
  have := (lim.comp (tendsto_add_atTop_nat 1)).sub lim
  rw [sub_self] at this
  obtain ⟨k, hk⟩ := (this.eventually_mem hU).exists
  have lt : φ k < φ (k + 1) := hφ k.lt_succ_self
  refine ⟨φ (k + 1) - φ k, Nat.sub_ne_zero_of_lt lt, F (φ (k + 1)) - F (φ k), ?_⟩
  convert hk using 1
  rw [lattice_map_additive_matrix_quadratic_forms_3, sub_nsmul _ lt.le]
  simp only [Function.comp_apply]
  abel

theorem projection_onto_lattice.idempotent_discrete_scaling (h : projection_onto_lattice Ω e)
    (discrete : ∀ K, IsCompact K →
      {y ∈ K | ∃ l, y = cast_integer_to_real_pair l - e (cast_integer_to_real_pair l)}.Finite) :
    ∃ δ : ℕ, δ ≠ 0 ∧ ∀ l, ∃ l', δ • e (cast_integer_to_real_pair l) = cast_integer_to_real_pair l' := by
  classical
  obtain ⟨U, hU, fixed⟩ : ∃ U ∈ 𝓝 (0 : phase_space_pair (Fin g)), ∀ w, e w = w → ∀ l,
    w - cast_integer_to_real_pair l ∈ U → e (cast_integer_to_real_pair l) = cast_integer_to_real_pair l := by
    have fin := (discrete _ (isCompact_closedBall (0 : phase_space_pair (Fin g)) 1)).subset
      (Set.sdiff_subset (t := {0}))
    have cont : Continuous fun x => e x - x := e.continuous_of_finiteDimensional.sub continuous_id
    refine ⟨_, cont.continuousAt.preimage_mem_nhds (by
      simpa only [map_zero, sub_zero] using inter_mem (Metric.closedBall_mem_nhds
        (0 : phase_space_pair (Fin g)) one_pos)
        (fin.isClosed.isOpen_compl.mem_nhds fun k => k.2 rfl)), fun w hw l hl => ?_⟩
    rw [Set.mem_preimage, map_sub, hw, sub_sub_sub_cancel_left] at hl
    by_contra kernel_nonzero
    exact hl.2 ⟨⟨hl.1, l, rfl⟩, fun k => kernel_nonzero (sub_eq_zero.1 k).symm⟩
  have span : ∀ y, e y ∈ Submodule.span ℝ {x | e x = x ∧ ∃ l, x = cast_integer_to_real_pair l} := fun y => by
    refine (Submodule.closed_of_finiteDimensional _).closure_subset
      (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨n, hn, l, hl, hl'⟩ :=
      scalar_multiple_in_neighborhood (e y) (inter_mem hU (Metric.ball_mem_nhds 0 hε))
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
    refine ⟨(n : ℝ)⁻¹ • cast_integer_to_real_pair l, Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨fixed _ (by rw [map_nsmul, h.idempotent]) l hl, l, rfl⟩), ?_⟩
    rw [mem_ball_zero_iff] at hl'
    rw [dist_eq_norm, ← inv_smul_smul₀ (zero_lt_one.trans_le hn').ne' (e y), ← smul_sub, norm_smul,
      Nat.cast_smul_eq_nsmul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by
      simpa using inv_le_one_of_one_le₀ hn')).trans_lt hl'
  obtain ⟨b, hb, hs, li⟩ := exists_linearIndependent ℝ {x | e x = x ∧ ∃ l, x = cast_integer_to_real_pair l}
  have small : ∀ᶠ x in 𝓝 (0 : phase_space_pair (Fin g)), ∀ w ∈ b, |bilinear_form_real_instance g w x| < 1 :=
    (eventually_all_finite li.setFinite).2 fun w _ =>
      (bilinear_form_real_instance g w).continuous_of_finiteDimensional.abs.continuousAt.eventually_lt
        continuousAt_const (by simp)
  have reindex_valuation : ∀ l, ∃ n : ℕ, n ≠ 0 ∧ ∃ l', n • e (cast_integer_to_real_pair l) = cast_integer_to_real_pair l' := fun l => by
    obtain ⟨n, hn, l', hl, hl'⟩ := scalar_multiple_in_neighborhood (e (cast_integer_to_real_pair l)) (inter_mem hU small)
    refine ⟨n, hn, l', sub_eq_zero.1 ?_⟩
    have fix : e (n • e (cast_integer_to_real_pair l)) = n • e (cast_integer_to_real_pair l) := by
      rw [map_nsmul, h.idempotent]
    have fix' : e (n • e (cast_integer_to_real_pair l) - cast_integer_to_real_pair l') = n • e
      (cast_integer_to_real_pair l) - cast_integer_to_real_pair l' := by rw [map_sub, fix, fixed _ fix l' hl]
    have zero : ∀ w ∈ Submodule.span ℝ b,
      bilinear_form_real_instance g w (n • e (cast_integer_to_real_pair l) - cast_integer_to_real_pair l') = 0 := fun w hw => by
      refine Submodule.span_le
        (p := LinearMap.ker ((bilinear_form_real_instance g).flip (n • e (cast_integer_to_real_pair l) - cast_integer_to_real_pair l'))).2
        (fun w hw => ?_) hw
      obtain ⟨hw₁, k, rfl⟩ := hb hw
      have lt := hl' _ hw
      change bilinear_form_real_instance g (cast_integer_to_real_pair k) (n • e (cast_integer_to_real_pair l) - cast_integer_to_real_pair l') = 0
      rw [map_sub, map_nsmul, bilinear_form_instance_agrees, bilinear_form_instance_agrees, ← h.adjoint, hw₁,
        bilinear_on_lattice_components, bilinear_on_lattice_components,
        nsmul_eq_mul] at lt ⊢
      exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast lt)
    generalize n • e (cast_integer_to_real_pair l) - cast_integer_to_real_pair l' = x at fix' zero
    have key := zero _ (hs ▸ span (x.2, -x.1))
    rw [bilinear_form_instance_agrees, h.adjoint, fix', symplectic_form_gaussian_sum_identities, neg_dotProduct, sub_neg_eq_add] at key
    have p : ∀ u : Fin g → ℝ, 0 ≤ u ⬝ᵥ u := fun u => Finset.sum_nonneg fun i _ => mul_self_nonneg _
    exact Prod.ext (dotProduct_self_eq_zero.1 (by linarith [p x.1, p x.2]))
      (dotProduct_self_eq_zero.1 (by linarith [p x.1, p x.2]))
  choose n hn m hm using reindex_valuation
  obtain ⟨s, gen⟩ := Module.Finite.fg_top (R := ℤ) (M := (Fin g → ℤ) × (Fin g → ℤ))
  refine ⟨∏ l ∈ s, n l, Finset.prod_ne_zero_iff.2 fun l _ => hn l, fun l => ?_⟩
  induction (gen ▸ Submodule.mem_top : l ∈ Submodule.span ℤ (s : Set _))
    using Submodule.span_induction with
  | mem l hl =>
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem n hl
    exact ⟨(k : ℤ) • m l, by
      rw [hk, mul_nsmul, hm, lattice_map_smul_gaussian_sum_identities, Int.cast_natCast, Nat.cast_smul_eq_nsmul]⟩
  | zero => exact ⟨0, by simp [embedding_of_zero_is_zero]⟩
  | add l l' _ _ a a' =>
    obtain ⟨k, hk⟩ := a
    obtain ⟨k', hk'⟩ := a'
    exact ⟨k + k', by rw [lattice_map_additive_gaussian_sum_identities, lattice_map_additive_gaussian_sum_identities, map_add, smul_add, hk, hk']⟩
  | smul z l _ a =>
    obtain ⟨k, hk⟩ := a
    exact ⟨z • k, by rw [lattice_map_smul_gaussian_sum_identities, lattice_map_smul_gaussian_sum_identities, map_smul, smul_comm, hk]⟩

end matrix_quadratic_forms

end
