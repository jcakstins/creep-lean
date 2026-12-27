module

public import Part5.OneDwell

/-!
# The cycle from the laws of plasticity, and its steady state for creep

`CyclicDwell.lean` takes the stress of a perfectly plastic slice after a strain step as the trial
stress held within the yield stress (`clampY`), and the stress drop of a dwell as a given function
of its start. Here both are derived.

* A slice that obeys the laws of perfect plasticity has that stress after any monotone strain
  step (`K0`), and such a path exists (`K0a`). Unloading and reloading give `nextStart` (`K0b`),
  with elastic follow-up in the dwell too (`K0c`).
* The stress drop of a dwell of fixed length meets the hypotheses of `K3` for any creep law that
  is positive in tension (`K3a`). The start-of-dwell stress of every slice therefore tends to
  `max(0, min(σy, R − σy))` (`K3b`), for Norton's law in particular (`K3c`).
* That stress is at most `R/2` and reaches it only for `σy = R/2` (`K3d`).
* In the steady cycle the plastic strain in compression is the creep strain of the dwell (`K5a`).
* Where a slice of a layer has more, or less, creep strain per steady cycle than the bulk (`K6`).

Status: every statement here is **proved** (no `sorry`).
-/

@[expose] public section

open Set Filter Topology

open Part1 Part2

namespace Part5

/-! ### Perfect plasticity -/

/-- `IsPlasticStep E σy e σ p` : a slice of modulus `E` and yield stress `σy` over the interval
`[0, 1]` of a load step, with total strain `e`, stress `σ` and plastic strain `p`.

* `elastic` : the stress changes by the modulus times the change of elastic strain.
* `yield`   : the stress stays within the yield stress.
* `up`      : plastic strain can grow only while the stress is at the tensile yield stress.
* `down`    : it can fall only while the stress is at the compressive yield stress. -/
structure IsPlasticStep (E σy : ℝ) (e σ p : ℝ → ℝ) : Prop where
  cont : ContinuousOn σ (Icc 0 1)
  elastic : ∀ u ∈ Icc (0 : ℝ) 1, σ u = σ 0 + E * ((e u - e 0) - (p u - p 0))
  yield : ∀ u ∈ Icc (0 : ℝ) 1, |σ u| ≤ σy
  up : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, x ≤ y → (∀ u ∈ Ioc x y, σ u < σy) → p y ≤ p x
  down : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, x ≤ y → (∀ u ∈ Ioc x y, -σy < σ u) → p x ≤ p y

theorem clampY_neg {σy : ℝ} (hσy : 0 ≤ σy) (s : ℝ) : clampY σy (-s) = -clampY σy s := by
  unfold clampY
  rcases le_total s σy with h | h <;> rcases le_total (-σy) s with h' | h'
  · rw [min_eq_right (by linarith), max_eq_right (by linarith), min_eq_right h, max_eq_right h']
  · rw [min_eq_left (by linarith), max_eq_right (by linarith), min_eq_right h, max_eq_left h',
      neg_neg]
  · rw [min_eq_right (by linarith), max_eq_left (by linarith), min_eq_left h,
      max_eq_right (by linarith)]
  · rw [min_eq_right (by linarith), max_eq_left (by linarith), min_eq_left h,
      max_eq_right (by linarith)]

/-- Tension and compression exchanged. -/
theorem IsPlasticStep.neg {E σy : ℝ} {e σ p : ℝ → ℝ} (h : IsPlasticStep E σy e σ p) :
    IsPlasticStep E σy (fun u => -e u) (fun u => -σ u) (fun u => -p u) where
  cont := h.cont.neg
  elastic u hu := by
    rw [h.elastic u hu]
    ring
  yield u hu := by
    rw [abs_neg]
    exact h.yield u hu
  up x hx y hy hxy hin := neg_le_neg (h.down x hx y hy hxy fun u hu => by linarith [hin u hu])
  down x hx y hy hxy hin := neg_le_neg (h.up x hx y hy hxy fun u hu => by linarith [hin u hu])

/-- A stress that is somewhere at the value `v` in `[0, 1]` is so for a last time. -/
theorem exists_last {σ : ℝ → ℝ} {v : ℝ} (hc : ContinuousOn σ (Icc 0 1))
    (hex : ∃ u ∈ Icc (0 : ℝ) 1, σ u = v) :
    ∃ w ∈ Icc (0 : ℝ) 1, σ w = v ∧ ∀ u ∈ Ioc w 1, σ u ≠ v := by
  have hcomp : IsCompact (Icc (0 : ℝ) 1 ∩ σ ⁻¹' {v}) :=
    isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨u, hu, huv⟩ := hex
  obtain ⟨w, hw, hmax⟩ := hcomp.exists_isGreatest ⟨u, hu, huv⟩
  refine ⟨w, hw.1, hw.2, fun x hx hxv => ?_⟩
  exact absurd (hmax ⟨⟨hw.1.1.trans hx.1.le, hx.2⟩, hxv⟩) (not_le.mpr hx.1)

/-- Unloading: the stress after a falling strain. -/
theorem IsPlasticStep.unload {E σy : ℝ} {e σ p : ℝ → ℝ} (hE : 0 < E)
    (h : IsPlasticStep E σy e σ p) (he : AntitoneOn e (Icc 0 1)) :
    σ 1 = clampY σy (σ 0 + E * (e 1 - e 0)) := by
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hb := fun u hu => abs_le.mp (h.yield u hu)
  have he1 : e 1 ≤ e 0 := he i0 i1 zero_le_one
  -- no plastic strain in tension
  have hup : p 1 ≤ p 0 := by
    by_cases hex : ∃ u ∈ Icc (0 : ℝ) 1, σ u = σy
    · obtain ⟨w, hw, hwv, hlast⟩ := exists_last h.cont hex
      have h1 : p 1 ≤ p w := h.up w hw 1 i1 hw.2 fun u hu =>
        (hb u ⟨hw.1.trans hu.1.le, hu.2⟩).2.lt_of_ne (hlast u hu)
      have h2 := h.elastic w hw
      have h3 : 0 ≤ E * ((e w - e 0) - (p w - p 0)) := by linarith [(hb 0 i0).2]
      have h4 := nonneg_of_mul_nonneg_right h3 hE
      linarith [he i0 hw hw.1]
    · exact h.up 0 i0 1 i1 zero_le_one fun u hu =>
        (hb u ⟨hu.1.le, hu.2⟩).2.lt_of_ne fun hc => hex ⟨u, ⟨hu.1.le, hu.2⟩, hc⟩
  have hfin := h.elastic 1 i1
  by_cases hex : ∃ u ∈ Icc (0 : ℝ) 1, σ u = -σy
  · obtain ⟨w, hw, hwv, hlast⟩ := exists_last h.cont hex
    have h1 : p w ≤ p 1 := h.down w hw 1 i1 hw.2 fun u hu =>
      (hb u ⟨hw.1.trans hu.1.le, hu.2⟩).1.lt_of_ne' (hlast u hu)
    have h2 := h.elastic w hw
    have h3 : σ 1 - σ w = E * ((e 1 - e w) - (p 1 - p w)) := by
      rw [hfin, h2]
      ring
    have h4 : σ 1 ≤ -σy := by
      have := mul_nonneg hE.le
        (by linarith [he hw i1 hw.2] : 0 ≤ -((e 1 - e w) - (p 1 - p w)))
      linarith
    have h5 : σ 1 = -σy := le_antisymm h4 (hb 1 i1).1
    have h6 : σ 0 + E * (e 1 - e 0) ≤ -σy := by
      have := mul_nonneg hE.le (sub_nonneg.mpr hup)
      linarith
    unfold clampY
    rw [max_eq_left ((min_le_right _ _).trans h6)]
    exact h5
  · have h1 : p 0 ≤ p 1 := h.down 0 i0 1 i1 zero_le_one fun u hu =>
      (hb u ⟨hu.1.le, hu.2⟩).1.lt_of_ne' fun hc => hex ⟨u, ⟨hu.1.le, hu.2⟩, hc⟩
    have h2 : σ 1 = σ 0 + E * (e 1 - e 0) := by
      rw [hfin, le_antisymm hup h1]
      ring
    unfold clampY
    rw [← h2, min_eq_right (hb 1 i1).2, max_eq_right (hb 1 i1).1]

/-- **K0 (the stress of a perfectly plastic slice after a strain step).** Let the strain rise or
fall without turning back. Then the stress at the end is the elastic trial stress
`σ(0) + E·Δe` held within the yield stress, and the plastic strain has changed by the excess of
the trial stress over it, divided by the modulus. -/
theorem IsPlasticStep.stress_eq {E σy : ℝ} {e σ p : ℝ → ℝ} (hE : 0 < E)
    (h : IsPlasticStep E σy e σ p) (he : AntitoneOn e (Icc 0 1) ∨ MonotoneOn e (Icc 0 1)) :
    σ 1 = clampY σy (σ 0 + E * (e 1 - e 0)) ∧
      p 1 - p 0 = (σ 0 + E * (e 1 - e 0) - clampY σy (σ 0 + E * (e 1 - e 0))) / E := by
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h1 : σ 1 = clampY σy (σ 0 + E * (e 1 - e 0)) := by
    rcases he with he | he
    · exact h.unload hE he
    · have hσy : 0 ≤ σy := (abs_nonneg _).trans (h.yield 0 i0)
      have := h.neg.unload hE fun x hx y hy hxy => neg_le_neg (he hx hy hxy)
      rw [show -σ 0 + E * (-e 1 - -e 0) = -(σ 0 + E * (e 1 - e 0)) by ring,
        clampY_neg hσy] at this
      exact neg_injective this
  refine ⟨h1, ?_⟩
  rw [← h1, h.elastic 1 i1]
  field_simp
  ring

/-- **K0a (such a path exists).** For every continuous strain that falls without turning back and
every start within yield, the trial stress held within the yield stress, with the plastic strain
that it implies, obeys the laws of `IsPlasticStep`. A rising strain is the mirror image
(`IsPlasticStep.neg`). -/
theorem exists_isPlasticStep {E σy s : ℝ} {e : ℝ → ℝ} (hE : 0 < E) (hs : |s| ≤ σy)
    (hc : ContinuousOn e (Icc 0 1)) (he : AntitoneOn e (Icc 0 1)) :
    ∃ σ p : ℝ → ℝ, σ 0 = s ∧ IsPlasticStep E σy e σ p := by
  have hs' := abs_le.mp hs
  have hσy : 0 ≤ σy := (abs_nonneg _).trans hs
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  set tr : ℝ → ℝ := fun u => s + E * (e u - e 0) with htr
  have htr0 : tr 0 = s := by simp [htr]
  have htop : ∀ u ∈ Icc (0 : ℝ) 1, tr u ≤ s := fun u hu => by
    have := mul_nonneg hE.le (sub_nonneg.mpr (he i0 hu hu.1))
    simp only [htr]
    linarith
  have hanti : AntitoneOn tr (Icc 0 1) := fun x hx y hy hxy => by
    have := mul_le_mul_of_nonneg_left (he hx hy hxy) hE.le
    simp only [htr]
    linarith
  -- in unloading the stress is `max(−σy, trial)`
  refine ⟨fun u => max (-σy) (tr u), fun u => (tr u - max (-σy) (tr u)) / E, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · simp only [htr0]
    exact max_eq_right hs'.1
  · exact ContinuousOn.sup continuousOn_const
      (continuousOn_const.add (continuousOn_const.mul (hc.sub continuousOn_const)))
  · intro u _
    simp only [htr0, max_eq_right hs'.1, sub_self, zero_div, sub_zero]
    have : tr u = s + E * (e u - e 0) := rfl
    field_simp
    linarith
  · intro u hu
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) ((htop u hu).trans hs'.2)⟩
  · intro x hx y hy hxy _
    refine div_le_div_of_nonneg_right ?_ hE.le
    have h1 := hanti hx hy hxy
    rcases le_total (-σy) (tr x) with hx' | hx' <;> rcases le_total (-σy) (tr y) with hy' | hy'
    · rw [max_eq_right hx', max_eq_right hy']
      linarith
    · rw [max_eq_right hx', max_eq_left hy']
      linarith
    · rw [max_eq_left hx', max_eq_right hy']
      linarith
    · rw [max_eq_left hx', max_eq_left hy']
      linarith
  · intro x hx y hy hxy hin
    rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    · refine div_le_div_of_nonneg_right ?_ hE.le
      have h1 : -σy < tr y := by
        rcases lt_max_iff.mp (hin y ⟨hlt, le_rfl⟩) with h | h
        · exact absurd h (lt_irrefl _)
        · exact h
      rw [max_eq_right h1.le, sub_self]
      linarith [le_max_right (-σy) (tr x)]

/-- **K0b (unloading and reloading).** A dwell that starts at `s` takes off the stress `ρ`. The
strain then falls by `Δε` and rises by `Δε` again. For a slice that obeys the laws of perfect
plasticity in both steps the next dwell starts at `nextStart σy (E·Δε) s ρ`. -/
theorem nextStart_of_plasticSteps {E σy Δε s ρ : ℝ} {e₁ σ₁ p₁ e₂ σ₂ p₂ : ℝ → ℝ} (hE : 0 < E)
    (h₁ : IsPlasticStep E σy e₁ σ₁ p₁) (h₂ : IsPlasticStep E σy e₂ σ₂ p₂)
    (hdown : AntitoneOn e₁ (Icc 0 1)) (hup : MonotoneOn e₂ (Icc 0 1))
    (hΔ₁ : e₁ 1 - e₁ 0 = -Δε) (hΔ₂ : e₂ 1 - e₂ 0 = Δε) (hstart : σ₁ 0 = s - ρ)
    (hturn : σ₂ 0 = σ₁ 1) : σ₂ 1 = nextStart σy (E * Δε) s ρ := by
  rw [(h₂.stress_eq hE (Or.inr hup)).1, hturn, (h₁.stress_eq hE (Or.inl hdown)).1, hΔ₁, hΔ₂,
    hstart, nextStart, show s - ρ + E * -Δε = s - ρ - E * Δε by ring]

/-- **K0c (the same with elastic follow-up).** With follow-up the strain of the section grows by `g`
in the dwell, and the unloading takes it back too. The next start is then that of `K0b` with
`ρ + E·g` in place of the stress drop `ρ`. That is the modulus times the creep strain of the slice
(`F1`), or times its inelastic strain if it yields in the dwell (`F1a`). -/
theorem nextStart_of_followUp {E σy Δε g s ρ : ℝ} {e₁ σ₁ p₁ e₂ σ₂ p₂ : ℝ → ℝ} (hE : 0 < E)
    (h₁ : IsPlasticStep E σy e₁ σ₁ p₁) (h₂ : IsPlasticStep E σy e₂ σ₂ p₂)
    (hdown : AntitoneOn e₁ (Icc 0 1)) (hup : MonotoneOn e₂ (Icc 0 1))
    (hΔ₁ : e₁ 1 - e₁ 0 = -(Δε + g)) (hΔ₂ : e₂ 1 - e₂ 0 = Δε) (hstart : σ₁ 0 = s - ρ)
    (hturn : σ₂ 0 = σ₁ 1) : σ₂ 1 = nextStart σy (E * Δε) s (ρ + E * g) := by
  rw [(h₂.stress_eq hE (Or.inr hup)).1, hturn, (h₁.stress_eq hE (Or.inl hdown)).1, hΔ₁, hΔ₂,
    hstart, nextStart, show s - ρ + E * -(Δε + g) = s - (ρ + E * g) - E * Δε by ring]

/-! ### The dwell as a function of its start stress -/

/-- **K3a (what a dwell of fixed length takes off).** Let the creep law `f` be non-decreasing, zero
at zero stress and positive in tension, and let `S x` be the strain-controlled dwell of length
`T > 0` that starts at `x ≥ 0`. The drop `ρ(x) = x − S x T` is not negative, does not exceed `x`,
and is at least one fixed positive amount for all starts above any given positive level. These
are the hypotheses of `K3`. -/
theorem dwellDrop_spec {E T : ℝ} {f : ℝ → ℝ} {S : ℝ → ℝ → ℝ} (hE : 0 < E) (hT : 0 < T)
    (hf : Monotone f) (hf0 : f 0 = 0) (hfpos : ∀ s, 0 < s → 0 < f s)
    (hS : ∀ x, 0 ≤ x → IsDwell E (fun _ => 1) f x T (S x)) :
    (∀ x, 0 ≤ x → 0 ≤ x - S x T) ∧ (∀ x, 0 ≤ x → x - S x T ≤ x) ∧
      ∀ ℓ, 0 < ℓ → ∃ δ, 0 < δ ∧ ∀ x, ℓ ≤ x → δ ≤ x - S x T := by
  have iT : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  have hb := fun x (hx : 0 ≤ x) => dwell_bounds hE (fun _ _ => one_pos) hf hf0 hx (hS x hx)
  refine ⟨fun x hx => sub_nonneg.mpr ((hb x hx).1 T iT).2,
    fun x hx => by linarith [((hb x hx).1 T iT).1], fun ℓ hℓ => ⟨ℓ - S ℓ T, ?_, fun x hx => ?_⟩⟩
  · -- a dwell that took nothing off would stand still under a positive creep rate
    have hle := ((hb ℓ hℓ.le).1 T iT).2
    refine sub_pos.mpr (hle.lt_of_ne fun heq => ?_)
    have hconst : ∀ t ∈ Icc 0 T, S ℓ t = ℓ := fun t ht =>
      le_antisymm ((hb ℓ hℓ.le).1 t ht).2 (heq.ge.trans ((hb ℓ hℓ.le).2 ht iT ht.2))
    have i0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
    have hd := (hS ℓ hℓ.le).deriv 0 i0
    have hd' : HasDerivWithinAt (S ℓ) 0 (Ici 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Ici 0) ℓ).congr_of_eventuallyEq ?_
        (hconst 0 (Ico_subset_Icc_self i0))
      filter_upwards [Icc_mem_nhdsGE hT] with t ht
      exact hconst t ht
    have huniq := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hd hd'
    rw [hconst 0 (Ico_subset_Icc_self i0)] at huniq
    have := mul_pos hE (hfpos ℓ hℓ)
    simp only [div_one] at huniq
    linarith
  · have key := (hardSlice_creep_ge (q := 1) hE hE hf hf hf0 (fun s _ => by rw [one_mul])
      (fun s _ => by rw [one_mul, one_mul]) hℓ.le (by rwa [one_mul]) (hS x (hℓ.le.trans hx))
      (hS ℓ hℓ.le) T iT).2.2
    rwa [div_le_div_iff_of_pos_right hE] at key

/-- **K3b (the steady start-of-dwell stress of every slice).** A slice of yield stress `σy > 0` is
cycled through the elastic stress range `R ≥ 0` with dwells of one length under strain control.
Its creep law and the family of dwells are those of `K3a`, and the start of each dwell follows
from the one before by `nextStart`. From any first start in `[0, σy]` the start-of-dwell stress
tends to

    max(0, min(σy, R − σy)),

and if `R ≤ 2σy` it does not rise from the second dwell on. -/
theorem startStress_tendsto_steady {E T σy R : ℝ} {f : ℝ → ℝ} {S : ℝ → ℝ → ℝ} {s : ℕ → ℝ}
    (hE : 0 < E) (hT : 0 < T) (hf : Monotone f) (hf0 : f 0 = 0) (hfpos : ∀ x, 0 < x → 0 < f x)
    (hS : ∀ x, 0 ≤ x → IsDwell E (fun _ => 1) f x T (S x)) (hσy : 0 < σy) (hR : 0 ≤ R)
    (h0 : 0 ≤ s 0) (h0' : s 0 ≤ σy)
    (hstep : ∀ k, s (k + 1) = nextStart σy R (s k) (s k - S (s k) T)) :
    Tendsto s atTop (𝓝 (max 0 (min σy (R - σy)))) ∧
      (R ≤ 2 * σy → Antitone fun k => s (k + 1)) := by
  obtain ⟨d0, d1, d2⟩ := dwellDrop_spec hE hT hf hf0 hfpos hS
  have hrange : ∀ k, 0 ≤ s k ∧ s k ≤ σy := by
    intro k
    induction k with
    | zero => exact ⟨h0, h0'⟩
    | succ k ih =>
      have e1 := d0 (s k) ih.1
      have e2 := d1 (s k) ih.1
      rw [hstep k]
      rcases le_total (2 * σy) R with h | h
      · rw [nextStart_reset hσy.le h (by linarith)]
        exact ⟨hσy.le, le_rfl⟩
      · rw [nextStart_shift hR h (by linarith)]
        exact ⟨le_max_of_le_left (by linarith), max_le (by linarith) (by linarith)⟩
  have hfall : R ≤ 2 * σy → (Antitone fun k => s (k + 1)) ∧
      Tendsto (fun k => s (k + 1)) atTop (𝓝 (max (R - σy) 0)) := fun h => by
    have hrec : ∀ k, s (k + 1) = max (s k - (s k - S (s k) T)) (R - σy) := fun k => by
      rw [hstep k, nextStart_shift hR h (by linarith [d0 (s k) (hrange k).1, (hrange k).2])]
    exact startStress_tendsto (s := fun k => s (k + 1)) (ρ := fun x => x - S x T) d0 d1 d2
      (hrange 1).1 (by rw [hrec 0]; exact le_max_right _ _) fun k => hrec (k + 1)
  refine ⟨?_, fun h => (hfall h).1⟩
  rcases le_total (2 * σy) R with h | h
  · -- the slice yields in both directions
    have hlim : max 0 (min σy (R - σy)) = σy := by
      rw [min_eq_left (by linarith), max_eq_right hσy.le]
    rw [hlim]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [hstep j, nextStart_reset hσy.le h]
    linarith [d0 (s j) (hrange j).1, (hrange j).2]
  · have hlim : max 0 (min σy (R - σy)) = max (R - σy) 0 := by
      rw [min_eq_right (by linarith), max_comm]
    rw [hlim, ← tendsto_add_atTop_iff_nat 1]
    exact (hfall h).2

/-- The Norton dwell of length `T` from any start `x ≥ 0`: the closed form, and no stress from a
start at zero. -/
noncomputable def nortonFrom (E A n x t : ℝ) : ℝ := if x = 0 then 0 else nortonRelax E A n 1 x t

theorem nortonFrom_isDwell {E A n T x : ℝ} (hE : 0 < E) (hA : 0 < A) (hn : 1 < n) (hx : 0 ≤ x) :
    IsDwell E (fun _ => 1) (norton A n) x T (nortonFrom E A n x) := by
  rcases hx.eq_or_lt with rfl | hpos
  · have hz : norton A n 0 = 0 := (norton_properties hA.le (by linarith)).2.2
    have h0 : nortonFrom E A n 0 = fun _ => 0 := by
      funext t
      simp [nortonFrom]
    rw [h0]
    refine ⟨rfl, continuousOn_const, fun t _ => ?_⟩
    simp only [hz, mul_zero]
    exact hasDerivWithinAt_const _ _ _
  · have : nortonFrom E A n x = nortonRelax E A n 1 x := by
      funext t
      simp [nortonFrom, hpos.ne']
    rw [this]
    exact nortonRelax_isDwell hE hA hn one_pos hpos

/-- **K3c (the same for Norton creep).** With Norton's law, `n > 1`, and dwells of any fixed length
`T > 0` in the closed form of relaxation, the start-of-dwell stress of every slice tends to
`max(0, min(σy, R − σy))`, and if `R ≤ 2σy` it does not rise from the second dwell on. Nothing
about the dwell is assumed. -/
theorem nortonStart_tendsto_steady {E A n T σy R : ℝ} {s : ℕ → ℝ} (hE : 0 < E) (hA : 0 < A)
    (hn : 1 < n) (hT : 0 < T) (hσy : 0 < σy) (hR : 0 ≤ R) (h0 : 0 ≤ s 0) (h0' : s 0 ≤ σy)
    (hstep : ∀ k, s (k + 1) = nextStart σy R (s k) (s k - nortonFrom E A n (s k) T)) :
    Tendsto s atTop (𝓝 (max 0 (min σy (R - σy)))) ∧
      (R ≤ 2 * σy → Antitone fun k => s (k + 1)) := by
  have hprop := norton_properties (A := A) (n := n) hA.le (by linarith)
  exact startStress_tendsto_steady hE hT hprop.1 hprop.2.2
    (fun x hx => by
      rw [norton_of_nonneg hx.le]
      exact mul_pos hA (Real.rpow_pos_of_pos hx _))
    (fun x hx => nortonFrom_isDwell hE hA hn hx) hσy hR h0 h0' hstep

/-- **K3d (half the range is the highest steady start).** For `R > 0` the steady start-of-dwell
stress is at most `R/2`, and it is `R/2` only for the slice with `σy = R/2`. -/
theorem steadyStart_le_half {σy R : ℝ} (hR : 0 < R) :
    max 0 (min σy (R - σy)) ≤ R / 2 ∧ (max 0 (min σy (R - σy)) = R / 2 ↔ σy = R / 2) := by
  have h1 : min σy (R - σy) ≤ R / 2 := by
    rcases le_total σy (R / 2) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  refine ⟨max_le (by linarith) h1, fun h => ?_, fun h => ?_⟩
  · have h2 : min σy (R - σy) = R / 2 := by
      rcases max_cases 0 (min σy (R - σy)) with ⟨h3, -⟩ | ⟨h3, -⟩
      · rw [h3] at h
        linarith
      · rwa [h3] at h
    have h3 := min_le_left σy (R - σy)
    have h4 := min_le_right σy (R - σy)
    linarith
  · rw [h, min_eq_left (by linarith), max_eq_right (by linarith)]

/-- **K5a (creep strain is undone in compression).** A slice with `σy ≤ R = E·Δε ≤ 2σy` is in its
steady cycle: it starts the dwell at `R − σy`, loses the stress `ρ ≥ 0` in it, and the strain
then falls and rises by `Δε` under the laws of perfect plasticity. On unloading the plastic
strain falls by `ρ/E`, the creep strain of the dwell, and the stress ends at `−σy`. On reloading
it does not change, and the stress returns to `R − σy`. The mean of the highest and the lowest
stress is `−(σy − R/2)`: compressive for `σy > R/2`. -/
theorem steadyCycle_plastic {E σy Δε ρ : ℝ} {e₁ σ₁ p₁ e₂ σ₂ p₂ : ℝ → ℝ} (hE : 0 < E)
    (hR : E * Δε ≤ 2 * σy) (hR' : σy ≤ E * Δε) (hρ : 0 ≤ ρ)
    (h₁ : IsPlasticStep E σy e₁ σ₁ p₁) (h₂ : IsPlasticStep E σy e₂ σ₂ p₂)
    (hdown : AntitoneOn e₁ (Icc 0 1)) (hup : MonotoneOn e₂ (Icc 0 1))
    (hΔ₁ : e₁ 1 - e₁ 0 = -Δε) (hΔ₂ : e₂ 1 - e₂ 0 = Δε) (hstart : σ₁ 0 = E * Δε - σy - ρ)
    (hturn : σ₂ 0 = σ₁ 1) :
    σ₁ 1 = -σy ∧ p₁ 1 - p₁ 0 = -(ρ / E) ∧ σ₂ 1 = E * Δε - σy ∧ p₂ 1 - p₂ 0 = 0 ∧
      ((E * Δε - σy) + -σy) / 2 = -(σy - E * Δε / 2) := by
  have hσy : 0 ≤ σy := by linarith
  obtain ⟨a1, a2⟩ := h₁.stress_eq hE (Or.inl hdown)
  obtain ⟨b1, b2⟩ := h₂.stress_eq hE (Or.inr hup)
  have t1 : σ₁ 0 + E * (e₁ 1 - e₁ 0) = -σy - ρ := by
    rw [hstart, hΔ₁]
    ring
  have c1 : clampY σy (-σy - ρ) = -σy := by
    unfold clampY
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  rw [t1, c1] at a1 a2
  have t2 : σ₂ 0 + E * (e₂ 1 - e₂ 0) = E * Δε - σy := by
    rw [hturn, a1, hΔ₂]
    ring
  have c2 : clampY σy (E * Δε - σy) = E * Δε - σy := by
    unfold clampY
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  rw [t2, c2] at b1 b2
  refine ⟨a1, ?_, b1, ?_, by ring⟩
  · rw [a2]
    ring
  · rw [b2, sub_self, zero_div]

/-- **K6 (where a slice of the layer is ahead of the bulk and where it is behind).** The bulk has
the yield stress `σB > 0` and creeps as `A·σⁿ`. A slice has the yield stress `σy`, is `m > 0`
times as stiff, and creeps `k > 0` times more slowly at the same stress. `R` is the elastic stress
range of the bulk, so that of the slice is `m·R`. Both are in their steady cycles under strain
control, so that by `K3b` they start their dwells, of any length `T`, at `max(0, min(σB, R − σB))`
and `max(0, min(σy, m·R − σy))`. Let `c` and `C` be the lower and the higher of `m` and `k^(1/n)`.

* If `σy ≥ (2m − c)·σB`, the slice has at most the creep strain of the bulk per cycle for every
  range up to `(σy + c·σB)/m`.
* If `σy ≥ C·σB`, it has at least that of the bulk for every range from `(σy + C·σB)/m` on. -/
theorem steadyCycle_regions {E A n m k σB σy R T : ℝ} {sB sL : ℝ → ℝ} (hE : 0 < E) (hA : 0 < A)
    (hn : 0 < n) (hm : 0 < m) (hk : 0 < k) (hσB : 0 < σB) (hT : 0 ≤ T)
    (hB : IsDwell E (fun _ => 1) (norton A n) (max 0 (min σB (R - σB))) T sB)
    (hL : IsDwell (m * E) (fun _ => 1) (norton (A / k) n) (max 0 (min σy (m * R - σy))) T sL) :
    ((2 * m - min m (k ^ (1 / n))) * σB ≤ σy → m * R ≤ σy + min m (k ^ (1 / n)) * σB →
        (sL 0 - sL T) / (m * E) ≤ (sB 0 - sB T) / E) ∧
      (max m (k ^ (1 / n)) * σB ≤ σy → σy + max m (k ^ (1 / n)) * σB ≤ m * R →
        (sB 0 - sB T) / E ≤ (sL 0 - sL T) / (m * E)) := by
  have iT : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hmE : 0 < m * E := mul_pos hm hE
  have hAk : 0 < A / k := div_pos hA hk
  obtain ⟨hge, hle⟩ := start_criterion_iff hE hA hn hm hk (le_max_left 0 (min σy (m * R - σy)))
    (le_max_left 0 (min σB (R - σB)))
  have hc0 : 0 < min m (k ^ (1 / n)) := lt_min hm (Real.rpow_pos_of_pos hk _)
  have hcm : min m (k ^ (1 / n)) ≤ m := min_le_left _ _
  have hC0 : 0 < max m (k ^ (1 / n)) := lt_max_of_lt_left hm
  rw [hB.init, hL.init]
  generalize min m (k ^ (1 / n)) = c at *
  generalize max m (k ^ (1 / n)) = C at *
  refine ⟨fun hy hR => ?_, fun hy hR => ?_⟩
  · have hstart : max 0 (min σy (m * R - σy)) ≤ c * max 0 (min σB (R - σB)) := by
      refine max_le (mul_nonneg hc0.le (le_max_left _ _)) ((min_le_right _ _).trans ?_)
      rcases le_total (2 * σB) R with h | h
      · rw [min_eq_left (by linarith), max_eq_right hσB.le]
        linarith
      · rw [min_eq_right (by linarith)]
        rcases le_total σB R with h' | h'
        · rw [max_eq_right (by linarith)]
          nlinarith [mul_nonneg (sub_nonneg.2 hcm) (sub_nonneg.2 h)]
        · rw [max_eq_left (by linarith)]
          nlinarith [mul_nonneg hm.le (sub_nonneg.2 h'),
            mul_nonneg (sub_nonneg.2 hcm) hσB.le]
    obtain ⟨h1, h2⟩ := hle.2 hstart
    exact nortonSlices_creep_le hE hmE hA hAk hn (le_max_left _ _) (le_max_left _ _) h1 h2 hB hL
      T iT
  · have hstart : C * max 0 (min σB (R - σB)) ≤ max 0 (min σy (m * R - σy)) := by
      have h1 : max 0 (min σB (R - σB)) ≤ σB := max_le hσB.le (min_le_left _ _)
      exact (mul_le_mul_of_nonneg_left h1 hC0.le).trans
        (le_max_of_le_right (le_min hy (by linarith)))
    obtain ⟨h1, h2⟩ := hge.2 hstart
    exact nortonSlices_creep_le hmE hE hAk hA hn (le_max_left _ _) (le_max_left _ _) h1 h2 hL hB
      T iT

/-- **K6a (between the two strain ranges).** Slice and bulk are those of `K6`, with `n > 1`, and the
slice is harder than `C·σB`. Then the length of the dwell decides at every strain range strictly
between the two of `K6`: there are dwells in which the slice has less creep strain than the bulk,
and dwells in which it has more. -/
theorem steadyCycle_between {E A n m k σB σy R : ℝ} (hE : 0 < E) (hA : 0 < A) (hn : 1 < n)
    (hm : 0 < m) (hk : 0 < k) (hσB : 0 < σB) (hy : max m (k ^ (1 / n)) * σB < σy)
    (hlow : σy + min m (k ^ (1 / n)) * σB < m * R)
    (hhigh : m * R < σy + max m (k ^ (1 / n)) * σB) :
    (∃ T, 0 ≤ T ∧ ∃ sL sB : ℝ → ℝ,
      IsDwell (m * E) (fun _ => 1) (norton (A / k) n) (max 0 (min σy (m * R - σy))) T sL ∧
      IsDwell E (fun _ => 1) (norton A n) (max 0 (min σB (R - σB))) T sB ∧
      (sL 0 - sL T) / (m * E) < (sB 0 - sB T) / E) ∧
    ∃ T, 0 ≤ T ∧ ∃ sL sB : ℝ → ℝ,
      IsDwell (m * E) (fun _ => 1) (norton (A / k) n) (max 0 (min σy (m * R - σy))) T sL ∧
      IsDwell E (fun _ => 1) (norton A n) (max 0 (min σB (R - σB))) T sB ∧
      (sB 0 - sB T) / E < (sL 0 - sL T) / (m * E) := by
  have hn0 : 0 < n := by linarith
  have hmE : 0 < m * E := mul_pos hm hE
  have hAk : 0 < A / k := div_pos hA hk
  obtain ⟨hge, hle⟩ := start_criterion_iff hE hA hn0 hm hk
    (le_max_left 0 (min σy (m * R - σy))) (le_max_left 0 (min σB (R - σB)))
  have hc0 : 0 < min m (k ^ (1 / n)) := lt_min hm (Real.rpow_pos_of_pos hk _)
  have hcm : min m (k ^ (1 / n)) ≤ m := min_le_left _ _
  have hmC : m ≤ max m (k ^ (1 / n)) := le_max_left _ _
  generalize min m (k ^ (1 / n)) = c at *
  generalize max m (k ^ (1 / n)) = C at *
  have hcB : 0 < c * σB := mul_pos hc0 hσB
  have hmB : m * σB ≤ C * σB := mul_le_mul_of_nonneg_right hmC hσB.le
  have hR : σB < R := lt_of_mul_lt_mul_left (by linarith) hm.le
  have eL : max 0 (min σy (m * R - σy)) = m * R - σy := by
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  have hB0 : 0 < max 0 (min σB (R - σB)) := lt_max_of_lt_right (lt_min hσB (by linarith))
  have hL0 : 0 < max 0 (min σy (m * R - σy)) := by
    rw [eL]
    linarith
  have habove : c * max 0 (min σB (R - σB)) < max 0 (min σy (m * R - σy)) := by
    have h1 : max 0 (min σB (R - σB)) ≤ σB := max_le hσB.le (min_le_left _ _)
    rw [eL]
    linarith [mul_le_mul_of_nonneg_left h1 hc0.le]
  have hbelow : max 0 (min σy (m * R - σy)) < C * max 0 (min σB (R - σB)) := by
    rw [eL]
    rcases le_total (2 * σB) R with h | h
    · rw [min_eq_left (by linarith), max_eq_right hσB.le]
      linarith
    · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      nlinarith [mul_nonneg (sub_nonneg.2 hmC) (sub_nonneg.2 hR.le)]
  constructor
  · by_contra hno
    push Not at hno
    exact absurd (hge.1 ((nortonSlices_creep_le_iff hmE hE hAk hA hn hL0 hB0).1
      fun T hT sL sB hL hB => by
        rw [← hL.init, ← hB.init]
        exact hno T hT sL sB hL hB)) (not_le.2 hbelow)
  · by_contra hno
    push Not at hno
    exact absurd (hle.1 ((nortonSlices_creep_le_iff hE hmE hA hAk hn hB0 hL0).1
      fun T hT sB sL hB hL => by
        rw [← hL.init, ← hB.init]
        exact hno T hT sL sB hL hB)) (not_le.2 habove)

end Part5
