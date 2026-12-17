import Proofs.product_manifold_charts
import Proofs.homogeneous_poly_identities
import Proofs.constrained_path_derivative
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter Topology derivation_frame_existence
namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace constrained_path_derivatives
variable {N k : ℕ}

theorem homogeneous_polynomial_derivative_identity {d : ℕ} {G : E k → hermitian_complex_structure N} {t v : E k} (hG : ∀ᶠ s in 𝓝 t, (G s).IsHomogeneous d)
    (hc : ∀ α, DifferentiableAt ℂ (fun s => (G s).coeff α) t) {γ : ℂ → E N} {ν : E N} (g : HasDerivAt γ ν 0)
    (z : ∀ᶠ s in 𝓝 (0 : ℂ), eval (γ s) (G (t + s • v)) = 0) : ∑ i, eval (γ 0) (pderiv i (G t)) * ν i +
      eval (γ 0) (∑ α ∈ Finset.finsuppAntidiag Finset.univ d, monomial α (fderiv ℂ (fun s => (G s).coeff α) t v)) = 0 := by
  have l := span_single t v
  have e : t = t + (0 : ℂ) • v := by simp
  have a : ∀ α, HasDerivAt (fun s : ℂ => (G (t + s • v)).coeff α - (G t).coeff α)
      (fderiv ℂ (fun s => (G s).coeff α) t v) 0 := fun α => ((hc α).hasFDerivAt.comp_hasDerivAt_of_eq 0 l e).sub_const _
  have F := (Box_g6_eval.shift_deriv g (G t)).fun_add (HasDerivAt.fun_sum (u := Finset.finsuppAntidiag Finset.univ d)
    fun α _ => (a α).fun_mul (Box_g6_eval.shift_deriv g (monomial α 1)))
  have t1 : Tendsto (fun s : ℂ => t + s • v) (𝓝 0) (𝓝 t) := by simpa using l.continuousAt.tendsto
  have := F.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq (by
    filter_upwards [t1.eventually hG, z] with s p q
    rw [Box_g6_eval.exp p] at q
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [q, ← Box_g6_eval.exp hG.self_of_nhds, zero_sub, add_neg_cancel]))
  simpa only [← e, sub_self, zero_mul, add_zero, map_sum, eval_monomial, one_mul] using this

end constrained_path_derivatives

theorem opaque_implication_chain : local_trivialization_existence_spectral_sl2_analytic_3 → homogeneous_fiber_properties → tangent_space_characterization_spectral_sl2_analytic := by
  intro ge cl n N k d a b J _ U G F y hy x hx v ν
  have make_tuple : ∀ (γ : ℂ → E N) ν, HasDerivAt γ ν 0 → γ 0 = x → (∀ᶠ t in 𝓝 (0 : ℂ), γ t ∈ span_set (G (y + t • v))) →
      ∀ j, polynomial_evaluation_pairing (G y) x ν j + eval x (tuple_l_a_P_Q_R d G y v j) = 0 := fun γ ν g e z j => by
    have h := constrained_path_derivatives.homogeneous_polynomial_derivative_identity (G := fun s => G s j) (d := d) (t := y) (v := v)
      (Eventually.mono (F.isOpen.mem_nhds hy) fun s m => F.form s m j)
      (fun α => (F.holo j α y hy).differentiableAt) g (z.mono fun s m => m.2 j)
    rw [e] at h
    exact h
  refine ⟨fun h => ?_, fun ⟨γ, g, e, z⟩ => make_tuple γ ν g e z⟩
  obtain ⟨Ω, D, O, l, L, P, g, sym_implies, hO, sub, hl⟩ := ge n N k d a b J U G F y hy x hx
  exact constrained_path_derivatives.existence_of_constrained_path g hx sym_implies hl hO
    (fun t m z c s s0 => (((cl N J (G t) z).2.2.2.2 d (F.form t (sub m)) c).2 s s0).1) make_tuple h

end ideal_saturation_main_theorems.spectral_sl2_analytic
