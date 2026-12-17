import Mathlib
set_option autoImplicit false

namespace ideal_saturation_main_theorems.spectral_sl2_analytic.matrix_determinant_diophantine_approximation
open Filter Topology Set
variable {Y Z F : Type} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace F] {π : Y → Z} {c' d' : OpenPartialHomeomorph Y F} {c d : OpenPartialHomeomorph Z F}
section
variable (h : ∀ y ∈ c'.source, π y ∈ c.source ∧ c' y = c (π y))
include h
theorem special_degree {z : F} (m : z ∈ c'.target) : z ∈ c.target ∧ π (c'.symm z) = c.symm z := by
  obtain ⟨p, q⟩ := h _ (c'.map_target m)
  rw [c'.right_inv m] at q
  exact ⟨q.symm ▸ c.map_source p, (c.left_inv p).symm.trans (congrArg c.symm q.symm)⟩
theorem flat_exists_with_properties (k : ∀ y ∈ d'.source, π y ∈ d.source ∧ d' y = d (π y)) {y : Y} (m : y ∈ c'.source) (m' : y ∈ d'.source) : d' ∘ c'.symm =ᶠ[𝓝 (c' y)] d ∘ c.symm := by
  filter_upwards [c'.open_target.mem_nhds (c'.map_source m), (c'.tendsto_symm m).eventually (d'.open_source.mem_nhds m')] with z p q
  exact (k _ q).2.trans (congrArg d (special_degree h p).2)
theorem matrix_content {y : Y} (m : y ∈ c'.source) : ContinuousAt π y := by
  refine ((c.continuousAt_symm (special_degree h (c'.map_source m)).1).comp (c'.continuousAt m)).congr ?_
  filter_upwards [c'.open_source.mem_nhds m] with x p
  exact (congrArg c.symm (h x p).2).trans (c.left_inv (h x p).1)
theorem measurable_sigma_exists_fiber {y : Y} (m : y ∈ c'.source) (m' : π y ∈ d.source) : ∃ e : OpenPartialHomeomorph Y F, y ∈ e.source ∧ ∀ x ∈ e.source, π x ∈ d.source ∧ e x = d (π x) := by
  have a : ∀ x ∈ c'.source, c.symm (c' x) = π x := fun x p => (congrArg c.symm (h x p).2).trans (c.left_inv (h x p).1)
  exact ⟨c'.trans (c.symm.trans d), ⟨m, (special_degree h (c'.map_source m)).1, (mem_of_eq_of_mem (a y m) m' :)⟩, fun x p => ⟨mem_of_eq_of_mem (a x p.1).symm p.2.2, congrArg d (a x p.1)⟩⟩
end

omit [TopologicalSpace Y] [TopologicalSpace Z] in
theorem ef {a : ℕ} (a0 : 0 < a) {Ω : Y → ℂ} {γ : ℂ} {x : Z} (n : γ ≠ 0) (p : ∀ y, π y = x → Ω y ^ a = γ) (b : ∀ ζ, ζ ^ a = γ → ∃! y, π y = x ∧ Ω y = ζ) :
    ∃ f : Fin a → Y, BijOn f univ (π ⁻¹' {x}) := by
  have : NeZero a := ⟨a0.ne'⟩
  obtain ⟨ω, w⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω a := ⟨_, Complex.isPrimitiveRoot_exp a a0.ne'⟩
  obtain ⟨ζ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq γ a0
  have z : ζ ≠ 0 := ne_zero_pow a0.ne' n
  choose f f1 f2 using fun i : Fin a => b (ω ^ i.1 * ζ) (by rw [mul_pow, pow_right_comm, w.pow_eq_one, one_pow, one_mul])
  refine ⟨f, fun i _ => (f1 i).1, fun i _ j _ e => Fin.ext (w.pow_inj i.2 j.2 (mul_right_cancel₀ z ((f1 i).2.symm.trans ((congrArg Ω e).trans (f1 j).2)))), fun y m => ?_⟩
  obtain ⟨i, l, e⟩ := w.eq_pow_of_pow_eq_one (ξ := Ω y / ζ) (by rw [div_pow, p y m, div_self n])
  exact ⟨⟨i, l⟩, trivial, (f2 ⟨i, l⟩ y ⟨m, ((eq_div_iff z).1 e).symm⟩).symm⟩

theorem analytic_solution_set [T2Space Y] {a : ℕ} (b : ∀ x, ∃ f : Fin a → Y, BijOn f univ (π ⁻¹' {x}))
    (e : ∀ y, π y ∈ c.source → ∃ e : OpenPartialHomeomorph Y F, y ∈ e.source ∧ ∀ x ∈ e.source, π x ∈ c.source ∧ e x = c (π x)) {x : Z} (m : x ∈ c.source) :
    ∃ s : Fin a → OpenPartialHomeomorph Y F, (∀ i, ∀ y ∈ (s i).source, π y ∈ c.source ∧ s i y = c (π y)) ∧ ∀ᶠ z in 𝓝 (c x),
      (∀ i, z ∈ (s i).target) ∧ BijOn (fun i => (s i).symm z) univ (π ⁻¹' {c.symm z}) := by
  obtain ⟨f, hf⟩ := b x
  have p : ∀ i, π (f i) = x := fun i => hf.1 (mem_univ i)
  choose s s1 s2 using fun i => e (f i) (mem_of_eq_of_mem (p i) m)
  have q : ∀ i, s i (f i) = c x := fun i => (s2 i _ (s1 i)).2.trans (congrArg c (p i))
  have t : ∀ i, Tendsto (s i).symm (𝓝 (c x)) (𝓝 (f i)) := fun i => q i ▸ (s i).tendsto_symm (s1 i)
  refine ⟨s, s2, ?_⟩
  filter_upwards [eventually_all.2 fun i => (s i).open_target.eventually_mem (mem_of_eq_of_mem (q i).symm ((s i).map_source (s1 i))),
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun n : i ≠ j => ((t i).prodMk_nhds (t j)).eventually
      (isClosed_diagonal.isOpen_compl.eventually_mem fun o => n (hf.2.1 (mem_univ i) (mem_univ j) o))] with z u v
  have j : Function.Injective fun i => (s i).symm z := fun i j o => by_contra fun n => v i j n o
  refine ⟨u, fun i _ => (special_degree (s2 i) (u i)).2, j.injOn, fun y w => ?_⟩
  obtain ⟨g, hg⟩ := b (c.symm z)
  choose k _ pair_two_eq_add using fun i => hg.2.2 (show (s i).symm z ∈ π ⁻¹' {c.symm z} from (special_degree (s2 i) (u i)).2)
  obtain ⟨l, -, rfl⟩ := hg.2.2 w
  obtain ⟨i, rfl⟩ := Finite.injective_iff_surjective.1 (show Function.Injective k from fun i l o => j ((pair_two_eq_add i).symm.trans ((congrArg g o).trans (pair_two_eq_add l)))) l
  exact ⟨i, trivial, (pair_two_eq_add i).symm⟩

end ideal_saturation_main_theorems.spectral_sl2_analytic.matrix_determinant_diophantine_approximation
