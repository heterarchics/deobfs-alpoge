import Proofs.directed_predicate_eventually
import Proofs.tensor_gen_injectivity

namespace bounded_height_framework.filter_structure_shift_lift_convexity
open valuation_derivation_degree.V Polynomial TensorProduct
open scoped Classical Polynomial.Bivariate

namespace tensor_map_injectivity_eventually
variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ}

theorem val_poly_in_subring {R : Subring K} (c : reduction_problem_data K L m) {p : K[X][Y]} (hp : ∀ i j, (p.coeff i).coeff j ∈ R) :
    c.val p ∈ gen R {c.φ, c.z} := by
  rw [reduction_problem_data.val, p.as_sum_support_C_mul_X_pow, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_mul, map_pow, aevalAeval_C, aevalAeval_Y, aeval_eq_sum_range]
  refine mul_mem (sum_mem fun j _ => ?_) (pow_mem (mem_gen_of_mem_set (by simp)) _)
  rw [Algebra.smul_def]
  exact mul_mem (algebra_map_mem_gen (hp i j)) (pow_mem (mem_gen_of_mem_set (by simp)) _)

theorem ideal_membership_transfer_tensor_map_injectivity_eventually {R : Subring K} {s t : Set L} {h : L} (hh : h ∈ gen R s)
    (ht : ∀ y ∈ t, ∃ n : ℕ, h ^ n * y ∈ gen R s) : ∀ y ∈ gen R t, ∃ n : ℕ, h ^ n * y ∈ gen R s := by
  intro y hy
  induction hy using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | hx
    · exact ⟨0, by simpa using algebra_map_mem_gen ha⟩
    · exact ht x hx
  | zero => exact ⟨0, by simp⟩
  | one => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨k, hk⟩ := hy
    exact ⟨n + k, by convert add_mem (mul_mem (pow_mem hh k) hn) (mul_mem (pow_mem hh n) hk) using 1; ring⟩
  | neg x _ hx =>
    obtain ⟨n, hn⟩ := hx
    exact ⟨n, by simpa using hn⟩
  | mul x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨k, hk⟩ := hy
    exact ⟨n + k, by convert mul_mem hn hk using 1; ring⟩

end tensor_map_injectivity_eventually
open tensor_map_injectivity_eventually

theorem structural_result_placeholder (h : level_three_axiom_with_integral_basis_base_change) : ultraproduct_transfer_framework := by
  intro K L _ _ _ _ _ _
  refine ⟨eventually_mem_span_generated, fun m Q d k Δ => ⟨eventually_derivation_iterate Q d k Δ, fun R R' G le _ H => ?_⟩⟩
  have part : ∀ b z, mul H (Set.range fun i => Δ.e i / Δ.u b) z = 0 → z = 0 := fun b z hz => by
    obtain ⟨β, hβ, e⟩ := G.cover b
    have l : ∀ c ∈ Δ.torsor_construction b, gen R {c.φ, c.z} ≤ Δ.ring R b := fun c hc => by
      obtain ⟨e, -, hz, -⟩ := G.local_deriv_bound b c hc
      exact gen_le_iff.2 ⟨fun _ => algebra_map_mem_gen, Set.pair_subset (e ▸ (G.mem b).2) hz⟩
    have hh : ∀ c ∈ Δ.torsor_construction b, c.val c.h ∈ Δ.ring R b := fun c hc =>
      l c hc (val_poly_in_subring c fun i j => ((G.local_deriv_bound b c hc).2.1.coeff i j).2)
    refine nilpotent_sum_annihilates (Δ.torsor_construction b).attach (fun c => 1 ⊗ₜ ⟨β c, hβ c⟩) (fun c => 1 ⊗ₜ ⟨_, hh c c.2⟩) ?_ z ?_
    · simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      rw [← tmul_sum, Algebra.TensorProduct.one_def]
      congr 1
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum, OneMemClass.coe_one, ← e, ← Finset.sum_attach (Δ.torsor_construction b)]
      rfl
    · rintro ⟨c, hc⟩ -
      obtain ⟨-, g, -, he, -⟩ := G.local_deriv_bound b c hc
      obtain ⟨-, -, -, f, f'⟩ := h.linear_vars_excluding K L m Q R c g
      exact (tensor_gen_injectivity_transfer_subring H (t := {c.φ, c.z, (c.val c.h)⁻¹}) (gen_le_iff.2 ⟨fun _ => algebra_map_mem_gen, Set.range_subset_iff.2 he⟩)
        ⟨_, hh c hc⟩ g.ne (mem_gen_of_mem_set (by simp)) fun y hy => ((f y).1 hy).imp fun _ a => l c hc a).1
        ((tensor_gen_iso_iff_injective H _).1 (f' R' le H)) z hz
  rintro s (rfl | rfl | rfl) <;> rw [tensor_gen_iso_iff_injective H]
  · exact part false
  · exact part true
  · have pair_zero_eq_encode_decode_state : Δ.f ≠ 0 := fun e => G.tr (e ▸ isAlgebraic_zero)
    have l : ∀ b, Δ.ring R b ≤ gen R (Set.range fun x : _ × _ => Δ.e x.1 / Δ.u x.2) := fun b =>
      gen_mono_x le_rfl (Set.range_subset_iff.2 fun i => ⟨(i, b), rfl⟩)
    refine (tensor_gen_injectivity_transfer_subring H (l false) ⟨Δ.f, (G.mem false).2⟩ pair_zero_eq_encode_decode_state (l true (G.mem true).2)
      (ideal_membership_transfer_tensor_map_injectivity_eventually (G.mem false).2 ?_)).2 (part false)
    rintro _ ⟨⟨i, _ | _⟩, rfl⟩
    · exact ⟨0, mem_gen_of_mem_set ⟨i, by simp⟩⟩
    · refine ⟨2, mem_gen_of_mem_set ⟨i, ?_⟩⟩
      change Δ.e i / Δ.η = Δ.f ^ 2 * (Δ.e i / (Δ.η * Δ.f ^ 2))
      rw [← div_div, mul_div_cancel₀ _ (pow_ne_zero 2 pair_zero_eq_encode_decode_state)]

end bounded_height_framework.filter_structure_shift_lift_convexity
