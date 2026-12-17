import Proofs.computable_function_closure
import Proofs.alg_closure_automorphisms
import Proofs.field_aut_complex_extension
import Proofs.standard_etale_chart

namespace group_action_lifting.T

open CategoryTheory AlgebraicGeometry Matrix galois_stabilizer_arithmetic
variable {p : Fin 6 → ℂ × ℂ} {M : intermediate_field_Q_galois_stabilizer_arithmetic} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {B : proper_integral_group_object_galois_stabilizer_arithmetic M} {σ τ : RingAut ℂ}

theorem exists_place_over_prime (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) (g : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic) : ∃ σ : RingAut ℂ, ∀ z, σ (e z) = e (g z) := by
  exact field_aut_extension_to_complex e g

theorem algebraic_closure_countable_theta_function_analytic_lattice : Countable algebraic_closure_Q_galois_stabilizer_arithmetic := Set.countable_univ_iff.1 ((Algebraic.countable ℚ algebraic_closure_Q_galois_stabilizer_arithmetic).mono
  fun x _ => (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x)

theorem forcing_amm_lemma {ι : Type} [Countable ι] (S₀ : Finset algebraic_closure_Q_galois_stabilizer_arithmetic) (C : ι → Set (stabilizer_of_intermediate_field M))
    (h₁ : ∀ g : stabilizer_of_intermediate_field M, (∀ z ∈ S₀, g.1 z = z) → ∃ i, g ∈ C i)
    (h₂ : ∀ i (g : stabilizer_of_intermediate_field M), (∀ z ∈ S₀, g.1 z = z) → g ∉ C i → ∃ S : Finset algebraic_closure_Q_galois_stabilizer_arithmetic, ∀ g' : stabilizer_of_intermediate_field M,
      (∀ z ∈ S₀, g'.1 z = z) → (∀ z ∈ S, g'.1 z = g.1 z) → g' ∉ C i) :
    ∃ (i : ι) (g₀ : stabilizer_of_intermediate_field M) (S : Finset algebraic_closure_Q_galois_stabilizer_arithmetic), (∀ z ∈ S₀, g₀.1 z = z) ∧ ∀ g : stabilizer_of_intermediate_field M,
      (∀ z ∈ S₀, g.1 z = z) → (∀ z ∈ S, g.1 z = g₀.1 z) → g ∈ C i := by
  classical
  have := algebraic_closure_countable_theta_function_analytic_lattice
  obtain ⟨i₀, -⟩ := h₁ 1 fun _ _ => rfl
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨z, hz⟩ := exists_surjective_nat (ι × algebraic_closure_Q_galois_stabilizer_arithmetic)
  by_contra! H
  have st : ∀ (n : ℕ) (x : {g : stabilizer_of_intermediate_field M // ∀ z ∈ S₀, g.1 z = z} × Finset algebraic_closure_Q_galois_stabilizer_arithmetic),
      ∃ y : {g : stabilizer_of_intermediate_field M // ∀ z ∈ S₀, g.1 z = z} × Finset algebraic_closure_Q_galois_stabilizer_arithmetic, x.2 ⊆ y.2 ∧ (z n).2 ∈ y.2 ∧
        (∀ a ∈ x.2, y.1.1.1 a = x.1.1.1 a) ∧ ∀ g : stabilizer_of_intermediate_field M, (∀ z ∈ S₀, g.1 z = z) →
          (∀ a ∈ y.2, g.1 a = y.1.1.1 a) → g ∉ C (z n).1 := fun n x => by
    obtain ⟨g, g1, g2, eta2_over_eta3_cubed⟩ := H (z n).1 x.1.1 x.2 x.1.2
    obtain ⟨S, hS⟩ := h₂ _ g g1 eta2_over_eta3_cubed
    exact ⟨(⟨g, g1⟩, insert (z n).2 (x.2 ∪ S)), fun a ha => by simp [ha], by simp, g2,
      fun g' a b => hS g' a fun c hc => b c (by simp [hc])⟩
  choose F f1 f2 parametric_hypotheses_imply_cardinality_bound pair_four_eq_and using st
  let x : ℕ → {g : stabilizer_of_intermediate_field M // ∀ z ∈ S₀, g.1 z = z} × Finset algebraic_closure_Q_galois_stabilizer_arithmetic :=
    Nat.rec (⟨1, fun _ _ => rfl⟩, ∅) F
  have mono : ∀ n, ∀ a ∈ (x n).2, ∀ m, n ≤ m → a ∈ (x m).2 ∧ (x m).1.1.1 a = (x n).1.1.1 a :=
    fun n a ha m l => by
      induction l with
      | refl => exact ⟨ha, rfl⟩
      | step _ ih => exact ⟨f1 _ _ ih.1, (parametric_hypotheses_imply_cardinality_bound _ _ a ih.1).trans ih.2⟩
  choose G hG using fun a : algebraic_closure_Q_galois_stabilizer_arithmetic => show ∃ b, ∀ᶠ m in Filter.atTop, (x m).1.1.1 a = b by
    obtain ⟨n, hn⟩ := hz (i₀, a)
    exact ⟨_, Filter.eventually_atTop.2 ⟨n + 1, fun m l =>
      (mono (n + 1) a (by simpa [hn] using f2 n (x n)) m l).2⟩⟩
  have triangular_map : ∀ a b c, ∃ g : RingAut algebraic_closure_Q_galois_stabilizer_arithmetic, G a = g a ∧ G b = g b ∧ G c = g c := fun a b c =>
    ((hG a).and ((hG b).and (hG c))).exists.elim fun m k => ⟨_, k.1.symm, k.2.1.symm, k.2.2.symm⟩
  let r : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic := ⟨⟨⟨G, (triangular_map 1 1 1).elim fun g k => k.1.trans (map_one g)⟩, fun a b =>
    (triangular_map a b (a * b)).elim fun g k => by simp only [k, map_mul]⟩,
    (triangular_map 0 0 0).elim fun g k => k.1.trans (map_zero g), fun a b =>
    (triangular_map a b (a + b)).elim fun g k => by simp only [k, map_add]⟩
  let g : stabilizer_of_intermediate_field M := ⟨RingEquiv.ofBijective r
    ((AlgebraicClosure.isAlgebraic ℚ).algHom_bijective r.toRatAlgHom), fun a ha =>
      (hG a).exists.elim fun m k => k.symm.trans ((x m).1.1.2 a ha)⟩
  have g_at_base : ∀ a ∈ S₀, g.1 a = a := fun a ha =>
    (hG a).exists.elim fun m k => k.symm.trans ((x m).1.2 a ha)
  obtain ⟨i, hi⟩ := h₁ g g_at_base
  obtain ⟨n, hn⟩ := hz (i, 0)
  refine pair_four_eq_and n (x n) g g_at_base (fun a ha => ?_) (hn ▸ hi)
  obtain ⟨m, k, l⟩ := ((hG a).and (Filter.eventually_ge_atTop (n + 1))).exists
  exact k.symm.trans (mono (n + 1) a ha m l).2

end group_action_lifting.T
