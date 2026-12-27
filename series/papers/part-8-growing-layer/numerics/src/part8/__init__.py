"""Part VIII: a body under load whose surface hardens and stiffens.

growing     a run of a body whose properties change, and the bound that it gives for a band
section     a strip of slices that stays plane, with a modulus of its own in each slice
layer       what a carburised layer is made of, and how it forms
wall        a strip of a wall with such a layer
steady      one steady state that bounds the damage for every course of the change
thin        the limit of a thin layer, without units
solid       a finite element model whose moduli change from step to step
tube        the boiler tube of Part VII with such a layer
held        what CalculiX does when a modulus grows under stress

Units: stress in MPa, time in hours, strain as a fraction, length in mm. A run counts stress over a
reference stress and strain over that stress and the largest modulus.
"""
