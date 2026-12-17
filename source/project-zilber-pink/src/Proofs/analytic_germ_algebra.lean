import Proofs.derivation_flatness

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.transcendence_flatness_framework.Q
open Matrix Filter Topology
variable {N : ℕ}

def analytic_at_zero_subalgebra (N : ℕ) : Subalgebra ℂ ((Fin N → ℂ) → ℂ) where
  carrier := {f | AnalyticAt ℂ f 0}
  mul_mem' := AnalyticAt.mul
  add_mem' := AnalyticAt.add
  algebraMap_mem' _ := analyticAt_const
theorem analytic_at_zero_subalgebra.analytic (f : analytic_at_zero_subalgebra N) : AnalyticAt ℂ f.1 0 := f.2
theorem analytic_at_zero_subalgebra.relation_monotone_zero_level (f : analytic_at_zero_subalgebra N) : ∀ᶠ v in 𝓝 0, DifferentiableAt ℂ f.1 v :=
  (analytic_at_zero_subalgebra.analytic f).eventually_analyticAt.mono fun _ => AnalyticAt.differentiableAt
def indicator_vec (a : Fin N) (f : analytic_at_zero_subalgebra N) : analytic_at_zero_subalgebra N := ⟨fun v => fderiv ℂ f.1 v (Pi.single a 1),
  ((ContinuousLinearMap.apply ℂ ℂ (Pi.single a 1 : Fin N → ℂ)).analyticAt _).comp (analytic_at_zero_subalgebra.analytic f).fderiv⟩
def ev (v : Fin N → ℂ) : analytic_at_zero_subalgebra N →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ => ℂ) v).comp (analytic_at_zero_subalgebra N).val
def homogenize_with_none (T : sq_matrix N ℂ) : (Fin N → ℂ) →L[ℂ] Fin N → ℂ := LinearMap.toContinuousLinearMap T.mulVecLin
def block_extract_lower_right (T : sq_matrix N ℂ) : analytic_at_zero_subalgebra N →ₐ[ℂ] analytic_at_zero_subalgebra N where
  toFun f := ⟨fun v => f.1 (homogenize_with_none T v), (analytic_at_zero_subalgebra.analytic f).comp_of_eq ((homogenize_with_none T).analyticAt 0) (map_zero _)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
def flat_up_to_order (N : ℕ) : Ideal (analytic_at_zero_subalgebra N) := RingHom.ker ((Germ.coeRingHom (𝓝 (0 : Fin N → ℂ))).comp (analytic_at_zero_subalgebra N).val.toRingHom)
theorem mem_vanishing_germ_ideal_iff {f : analytic_at_zero_subalgebra N} : f ∈ flat_up_to_order N ↔ ∀ᶠ v in 𝓝 0, f.1 v = 0 := Germ.coe_eq
theorem mul_vec_tendsto_zero (T : sq_matrix N ℂ) : Tendsto (homogenize_with_none T) (𝓝 0) (𝓝 0) := (homogenize_with_none T).continuous.tendsto' _ _ (map_zero _)
theorem vanishing_germ_ideal_is_prime : (flat_up_to_order N).IsPrime := by
  refine ⟨(Ideal.ne_top_iff_one _).2 fun h => one_ne_zero (mem_vanishing_germ_ideal_iff.1 h).self_of_nhds, fun {f g} h => ?_⟩
  rw [mem_vanishing_germ_ideal_iff, mem_vanishing_germ_ideal_iff, or_iff_not_imp_left]
  intro n
  obtain ⟨r, height_zero_real, hr⟩ := Metric.eventually_nhds_iff_ball.1 ((mem_vanishing_germ_ideal_iff.1 h).and
    ((analytic_at_zero_subalgebra.analytic f).eventually_analyticAt.and (analytic_at_zero_subalgebra.analytic g).eventually_analyticAt))
  obtain ⟨p, p1, p2⟩ := ((not_eventually.1 n).and_eventually (Metric.ball_mem_nhds _ height_zero_real)).exists
  exact mem_of_superset (Metric.ball_mem_nhds _ height_zero_real) (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (fun v a => (hr v a).2.2) (convex_ball _ _).isPreconnected p2 ((((hr p p2).2.1.continuousAt.eventually_ne p1).and
      (Metric.isOpen_ball.mem_nhds p2)).mono fun v a => (mul_eq_zero.1 (hr v a.2).1).resolve_left a.1))

theorem local_ring_existence (N : ℕ) : ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (R : derivation_eval_structure A N) (π : analytic_at_zero_subalgebra N →ₐ[ℂ] A), IsDomain A ∧ R.Loc ∧
    (∀ f g, π f = π g ↔ ∀ᶠ v in 𝓝 0, f.1 v = g.1 v) ∧ (∀ f, R.ev (π f) = f.1 0 ∧ ∀ a, R.d a (π f) = π (indicator_vec a f)) ∧
    ∀ T, ∃ ψ, R.Sub ψ T ∧ ∀ f, ψ (π f) = π (block_extract_lower_right T f) := by
  obtain ⟨A, _, _, π, good_dim, trace_zero_sl2_subalgebra, eq, li⟩ : ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (π : analytic_at_zero_subalgebra N →ₐ[ℂ] A), IsDomain A ∧
      Function.Surjective π ∧ (∀ f g, π f = π g ↔ ∀ᶠ v in 𝓝 0, f.1 v = g.1 v) ∧ ∀ (B : Type) [CommRing B] [Algebra ℂ B]
        (φ : analytic_at_zero_subalgebra N →ₐ[ℂ] B), (∀ f, (∀ᶠ v in 𝓝 0, f.1 v = 0) → φ f = 0) → ∃ ψ : A →ₐ[ℂ] B, ∀ f, ψ (π f) = φ f :=
    ⟨analytic_at_zero_subalgebra N ⧸ flat_up_to_order N, _, _, Ideal.Quotient.mkₐ ℂ _, (Ideal.Quotient.isDomain_iff_prime _).2 vanishing_germ_ideal_is_prime, Ideal.Quotient.mk_surjective,
      fun f g => Ideal.Quotient.eq.trans (mem_vanishing_germ_ideal_iff.trans (eventually_congr (.of_forall fun _ => sub_eq_zero))),
      fun B _ _ φ h => ⟨Ideal.Quotient.liftₐ _ φ fun f m => h f (mem_vanishing_germ_ideal_iff.1 m), fun _ => rfl⟩⟩
  obtain ⟨ε, hε⟩ := li ℂ (ev 0) fun f h => h.self_of_nhds
  have k : ∀ a, ∃ d : Derivation ℂ A A, ∀ f, d (π f) = π (indicator_vec a f) := fun a => by
    obtain ⟨d, hd⟩ : ∃ d : A → A, ∀ f, d (π f) = π (indicator_vec a f) := ⟨fun x => π (indicator_vec a (trace_zero_sl2_subalgebra x).choose), fun f => (eq _ _).2
      ((EventuallyEq.fderiv (𝕜 := ℂ) ((eq _ _).1 (trace_zero_sl2_subalgebra (π f)).choose_spec)).mono fun v e => congrArg (· (Pi.single a 1)) e)⟩
    refine ⟨.mk' ⟨⟨d, trace_zero_sl2_subalgebra.forall₂.2 fun f g => ?_⟩, fun s => trace_zero_sl2_subalgebra.forall.2 fun f => ?_⟩ (trace_zero_sl2_subalgebra.forall₂.2 fun f g => ?_), hd⟩
    · rw [← map_add, hd, hd, hd, ← map_add]
      exact (eq _ _).2 (((analytic_at_zero_subalgebra.relation_monotone_zero_level f).and (analytic_at_zero_subalgebra.relation_monotone_zero_level g)).mono fun v e => congrArg (· (Pi.single a 1)) (fderiv_add e.1 e.2))
    · change d (s • π f) = s • d (π f)
      rw [← map_smul, hd, hd, ← map_smul]
      exact (eq _ _).2 ((analytic_at_zero_subalgebra.relation_monotone_zero_level f).mono fun v e => congrArg (· (Pi.single a 1)) (fderiv_const_smul e s))
    · change d (π f * π g) = π f * d (π g) + π g * d (π f)
      rw [← map_mul, hd, hd, hd, ← map_mul, ← map_mul, ← map_add]
      exact (eq _ _).2 (((analytic_at_zero_subalgebra.relation_monotone_zero_level f).and (analytic_at_zero_subalgebra.relation_monotone_zero_level g)).mono fun v e => congrArg (· (Pi.single a 1)) (fderiv_mul e.1 e.2))
  choose d hd using k
  refine ⟨A, _, _, ⟨d, ε⟩, π, good_dim, trace_zero_sl2_subalgebra.forall.2 fun f h => ?_, eq, fun f => ⟨hε f, fun a => hd a f⟩, fun T => ?_⟩
  · have n : f.1 0 ≠ 0 := (hε f).symm.trans_ne h
    refine isUnit_iff_exists_inv.2 ⟨π ⟨_, (analytic_at_zero_subalgebra.analytic f).inv n⟩, ?_⟩
    rw [← map_mul, ← map_one π]
    exact (eq _ _).2 (((analytic_at_zero_subalgebra.analytic f).continuousAt.eventually_ne n).mono fun v e => mul_inv_cancel₀ e)
  obtain ⟨ψ, hψ⟩ := li A (π.comp (block_extract_lower_right T)) fun f h => ((eq _ 0).2 ((mul_vec_tendsto_zero T).eventually h)).trans (map_zero π)
  replace hψ : ∀ f, ψ (π f) = π (block_extract_lower_right T f) := hψ
  refine ⟨ψ, trace_zero_sl2_subalgebra.forall.2 fun f => ⟨?_, fun a => ?_⟩, hψ⟩
  · change ε _ = ε _
    rw [hψ, hε, hε]
    exact congrArg f.1 (map_zero (homogenize_with_none T))
  · change d a _ = ∑ b, T b a • ψ (d b _)
    simp only [hψ, hd, ← map_smul π, ← map_sum π]
    refine (eq _ _).2 (((mul_vec_tendsto_zero T).eventually (analytic_at_zero_subalgebra.relation_monotone_zero_level f)).mono fun v e => ?_)
    refine (congrArg (· (Pi.single a 1)) (e.hasFDerivAt.comp v (homogenize_with_none T).hasFDerivAt).fderiv).trans ?_
    refine Eq.trans ?_ (map_sum (ev v) _ _).symm
    change fderiv ℂ f.1 (homogenize_with_none T v) (T *ᵥ Pi.single a 1) = ∑ b, T b a • fderiv ℂ f.1 (homogenize_with_none T v) (Pi.single b 1)
    simp only [← map_smul, ← map_sum]
    refine congrArg _ (funext fun i => ?_)
    simp [Finset.sum_apply, Pi.single_apply]

end almost_complex_lattice_automorphic.transcendence_flatness_framework.Q
